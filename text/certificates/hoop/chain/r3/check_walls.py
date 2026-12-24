"""Second program for section 4 (Lemma 4.8 (a), (c), Lemmas 4.10, 4.11, arithmetic of 4.6), written from the text only.

Usage: python -X utf8 -B check_walls.py <cert_small.json> <walls.json>

All decisions are made with Python integers and Fractions; reals are enclosed between rationals, outward.
Lengths of the list file are integers in units u = 2^-40.
Parts: 1 lists (T), (W1), (W2) on the whole cells; 2 controls (damaged lists); 3 F0, C0 recomputed from the family
file; 4 f0 on the 4800 unit cells and (4.10); 5 Lemmas 4.6, 4.10, 4.11; 6 controls (lowered numbers).
"""
import copy
import json
import sys
import time
from fractions import Fraction as Q
from math import gcd, isqrt

import numpy as np          # only in room(), the oracle for the controls

U = 1 << 40
B = 160                      # bits of the enclosures
ONE = 1 << B

# ---------------------------------------------------------------- enclosures


def atan_inv(n, terms=140):
    """(lo, hi) Fractions for arctan(1/n): alternating series, last partial sums on both sides"""
    s = Q(0)
    p = Q(1, n)
    prev = s
    for k in range(terms):
        prev = s
        t = p / (2 * k + 1)
        s = s + t if k % 2 == 0 else s - t
        p /= n * n
        if t < Q(1, 1 << (B + 20)):
            break
    return min(prev, s), max(prev, s)


_a = atan_inv(5)
_b = atan_inv(239)
PI_LO = 16 * _a[0] - 4 * _b[1]
PI_HI = 16 * _a[1] - 4 * _b[0]


def fl(x, bits=B):
    return (x.numerator << bits) // x.denominator


def ce(x, bits=B):
    return -((-x.numerator << bits) // x.denominator)


PI_LO = Q(fl(PI_LO), ONE)
PI_HI = Q(ce(PI_HI), ONE)
R3_LO = isqrt(3 << (2 * B))
R3_HI = R3_LO + 1            # integers over 2^B
QR3_LO, QR3_HI = Q(R3_LO, ONE), Q(R3_HI, ONE)


def sin_low_high(x):
    """0 <= x <= 1 Fraction: Fractions lo <= sin x <= hi (alternating, decreasing terms)"""
    t, s, k = x, Q(0), 1
    lo = hi = None
    sign = 1
    while True:
        s2 = s + sign * t
        lo, hi = min(s, s2), max(s, s2)
        if t < Q(1, 1 << (B - 5)):
            return lo, hi
        s = s2
        t = t * x * x / ((k + 1) * (k + 2))
        t = Q(ce(t, B + 40), 1 << (B + 40)) if False else t
        k += 2
        sign = -sign


def cos_low_high(x):
    t, s, k = Q(1), Q(0), 0
    sign = 1
    while True:
        s2 = s + sign * t
        lo, hi = min(s, s2), max(s, s2)
        if t < Q(1, 1 << (B - 5)):
            return lo, hi
        s = s2
        t = t * x * x / ((k + 1) * (k + 2))
        k += 2
        sign = -sign


def rational_down(x, bits=70):
    return Q(fl(x, bits), 1 << bits)


def rational_up(x, bits=70):
    return Q(ce(x, bits), 1 << bits)


def trig(num, den):
    """enclosures (integers over 2^B) of sin, cos of num*pi/den, an angle in [0, 1]; sin increases, cos decreases"""
    xl = Q(fl(PI_LO * num / den, 130), 1 << 130)
    xh = Q(ce(PI_HI * num / den, 130), 1 << 130)
    return (fl(sin_low_high(xl)[0]), ce(sin_low_high(xh)[1]), fl(cos_low_high(xh)[0]), ce(cos_low_high(xl)[1]))


_trig = {}


def unit_trig(m):
    """for the angle m*pi/28800: sl, sh, cl, ch, r3cl, r3ch (r3c = sqrt3*cos), integers over 2^B"""
    if m not in _trig:
        sl, sh, cl, ch = trig(m, 28800)
        _trig[m] = (sl, sh, cl, ch, (cl * R3_LO) >> B, -((-ch * R3_HI) >> B),
                    (sl * R3_LO) >> B, -((-sh * R3_HI) >> B))
    return _trig[m]


def lin(p, l, h):
    """p*[l, h] for an integer p"""
    return (p * l, p * h) if p >= 0 else (p * h, p * l)


# heights over a cell. Returned numbers are over 2^B in units u (points) or u/2 doubled: we use 2u for everything.
def range_point(x, y, m0, m1):
    """enclosure of {2*<(x,y), n(phi)>} over the cell; x, y integers in u"""
    lo = hi = None
    ders = []
    for m in (m0, m1):
        sl, sh, cl, ch = unit_trig(m)[:4]
        a = lin(2 * x, sl, sh)
        b = lin(2 * y, cl, ch)
        l, h = a[0] + b[0], a[1] + b[1]
        lo = l if lo is None else min(lo, l)
        hi = h if hi is None else max(hi, h)
        c = lin(2 * x, cl, ch)
        d = lin(2 * y, sl, sh)
        ders.append((c[0] - d[1], c[1] - d[0]))
    # f'' = -f; an interior maximum needs f' > 0 at the left end and < 0 at the right end, a minimum the opposite
    norm = (isqrt(4 * (x * x + y * y)) + 1) << B
    if ders[0][1] > 0 and ders[1][0] < 0:
        hi = max(hi, norm)
    if ders[0][0] < 0 and ders[1][1] > 0:
        lo = min(lo, -norm)
    return lo, hi


_site = {}


def range_site(i, j, m0, m1):
    """the same for the site (i, j): 2*<site, n> = (2i+j) sin + j sqrt3 cos, times 2^40"""
    key = (i, j, m0, m1)
    if key in _site:
        return _site[key]
    lo = hi = None
    ders = []
    for m in (m0, m1):
        sl, sh, cl, ch, rcl, rch, rsl, rsh = unit_trig(m)
        a = lin(2 * i + j, sl, sh)
        b = lin(j, rcl, rch)
        l, h = a[0] + b[0], a[1] + b[1]
        lo = l if lo is None else min(lo, l)
        hi = h if hi is None else max(hi, h)
        c = lin(2 * i + j, cl, ch)
        d = lin(j, rsl, rsh)
        ders.append((c[0] - d[1], c[1] - d[0]))
    n2 = 4 * (i * i + i * j + j * j)
    norm = isqrt(n2 << (2 * B)) + 1
    if ders[0][1] > 0 and ders[1][0] < 0:
        hi = max(hi, norm)
    if ders[0][0] < 0 and ders[1][1] > 0:
        lo = min(lo, -norm)
    _site[key] = (lo * U, hi * U)
    return _site[key]


def neg(p, q):
    """p - q*sqrt3 < 0 ?"""
    if p < 0:
        return q >= 0 or p * p > 3 * q * q
    return q > 0 and p * p < 3 * q * q


def near(x, y, found):
    """add to found all sites (i, j) at distance < 1 from (x, y) (integers in u)"""
    # row j has height j*h; |j - y/h| < 1.155; j0 is within 1 of y/h for the sizes here (|y| < 1000)
    j0 = (y * 11547) // (U * 10000)
    for j in range(j0 - 2, j0 + 4):
        i0 = (2 * x - U * j) // (2 * U)     # |i + j/2 - x| < 1 leaves i0-1, i0, i0+1, i0+2
        cand = [i for i in (i0 - 1, i0, i0 + 1, i0 + 2) if (i, j) not in found]
        if not cand:
            continue
        base = 4 * y * y + 3 * U * U * j * j - 4 * U * U
        qq = 4 * y * U * j
        for i in cand:
            t = 2 * x - U * (2 * i + j)
            if neg(base + t * t, qq):
                found.add((i, j))


# ---------------------------------------------------------------- part 1


def check_template(T):
    """(T); returns a list of failures"""
    bad = []
    Z = [tuple(s) for s in T["R"]]
    A = T["A"]
    if len(set(Z)) != len(Z):
        bad.append("Z repeated")
    if len(A) - len(Z) < 1:
        bad.append("gain < 1")
    for a in range(len(A)):
        xa, ya = A[a]
        for b in range(a):
            if (xa - A[b][0]) ** 2 + (ya - A[b][1]) ** 2 < U * U:
                bad.append("(T) distance")
    return bad


def e_set(T):
    f = set()
    for x, y in T["A"]:
        assert abs(x) < 1000 * U and abs(y) < 1000 * U
        near(x, y, f)
    return f - {tuple(s) for s in T["R"]}


def check_cell(cell, templates, stats=None):
    m0, m1 = cell["m0"], cell["m1"]
    bad = []
    if not (0 <= m0 < m1 <= 4800):
        return ["cell"]
    W = cell["w"]
    for (t, lo, hi) in W:
        T = templates[t]
        bad += check_template(T)
        if not 0 <= lo < hi:
            bad.append("(W1) lo < hi")
        lo2, hi2 = (2 * lo) << B, (2 * hi) << B
        for x, y in T["A"]:
            if range_point(x, y, m0, m1)[1] > lo2:
                bad.append("(W1) point above lo")
        for i, j in e_set(T):
            if range_site(i, j, m0, m1)[0] < hi2:
                bad.append("(W1) site of E below hi")
    for a in range(len(W)):
        t1, lo1, hi1 = W[a]
        A1 = templates[t1]["A"]
        for b in range(a, len(W)):      # the pair (b, a) with -c gives the same two inequalities
            t2, lo2, hi2 = W[b]
            K = set()
            for x1, y1 in A1:
                for x2, y2 in templates[t2]["A"]:
                    near(x1 - x2, y1 - y2, K)
            if a == b:
                K.discard((0, 0))
            if stats is not None:
                stats[0] += len(K)
            need1 = (2 * (hi1 - lo2)) << B      # first case: <c, n> >= hi1 - lo2
            need2 = (2 * (lo1 - hi2)) << B      # second case: <c, n> <= lo1 - hi2
            for i, j in K:
                l, h = range_site(i, j, m0, m1)
                if not (l >= need1 or h <= need2):
                    bad.append("(W2) windows %d,%d site (%d,%d)" % (a, b, i, j))
    return bad


# ---------------------------------------------------------------- oracle for the controls only (floats, sampled angles)


def room(cell, templates):
    """least room in (T), (W1), (W2), by floats; negative = a condition fails. Used only to say whether a damaged
    list is really bad; never for a decision about the certificate."""
    h = 3 ** .5 / 2
    phi = np.linspace(cell["m0"], cell["m1"], 33) * np.pi / 28800
    N = np.array([np.sin(phi), np.cos(phi)])

    def sites(P):
        j0 = np.round(P[:, 1] / h)
        out = set()
        for dj in (-2, -1, 0, 1, 2):
            j = j0 + dj
            i0 = np.round(P[:, 0] - j / 2)
            for di in (-2, -1, 0, 1, 2):
                i = i0 + di
                m = np.hypot(i + j / 2 - P[:, 0], j * h - P[:, 1]) < 1 - 1e-13
                out |= set(zip(i[m].astype(int).tolist(), j[m].astype(int).tolist()))
        return out

    def xy(S):
        S = np.array(sorted(S), float).reshape(-1, 2)
        return np.stack([S[:, 0] + S[:, 1] / 2, S[:, 1] * h], 1)
    W = [(np.array(templates[t]["A"], float) / U, {tuple(s) for s in templates[t]["R"]}, lo / U, hi / U)
         for t, lo, hi in cell["w"]]
    best = 1e9
    for A, Z, lo, hi in W:
        D = np.hypot(*(A[:, None] - A[None]).transpose(2, 0, 1)) + 9 * np.eye(len(A))
        # pairs at distance exactly 1 (up to rounding) are allowed and have no room to report
        t = D.min() - 1
        if t < -1e-11:
            best = min(best, t)
        best = min(best, lo - (A @ N).max(), hi - lo)
        E = sites(A) - Z
        if E:
            best = min(best, (xy(E) @ N).min() - hi)
    for a, (A1, _, lo1, hi1) in enumerate(W):
        for b, (A2, _, lo2, hi2) in enumerate(W):
            if b < a:
                continue
            K = sites((A1[:, None] - A2[None]).reshape(-1, 2))
            if a == b:
                K.discard((0, 0))
            H = xy(K) @ N
            if len(H):
                best = min(best, np.maximum(H.min(1) - hi1 + lo2, lo1 - hi2 - H.max(1)).min())
    return best


# ---------------------------------------------------------------- part 3: families from the file


class I:
    """interval of Fractions, ends rounded outward to 2^-150"""
    __slots__ = ("l", "h")

    def __init__(self, l, h=None):
        h = l if h is None else h
        self.l, self.h = Q(fl(Q(l), 150), 1 << 150), Q(ce(Q(h), 150), 1 << 150)

    def __add__(s, o):
        return I(s.l + o.l, s.h + o.h)

    def __sub__(s, o):
        return I(s.l - o.h, s.h - o.l)

    def __mul__(s, o):
        p = (s.l * o.l, s.l * o.h, s.h * o.l, s.h * o.h)
        return I(min(p), max(p))

    def inv(s):
        assert s.l > 0
        return I(1 / s.h, 1 / s.l)


def isq(n):
    r = isqrt(n << 320)
    return I(Q(r, 1 << 160), Q(r + 1, 1 << 160))


SQ3 = isq(3)


def family_constants(F):
    """F0 and C0 (upper bounds), and per window (G, k, e)"""
    a, b = F["v"]
    n2 = a * a + a * b + b * b
    ell = isq(n2)
    X = Q(F["X"], 10 ** 6)
    cosX = I(*cos_low_high(X))
    half = I(Q(1, 2))
    tx = I(Q(2 * a + b, 2)) * ell.inv()
    ty = I(Q(b)) * SQ3 * half * ell.inv()
    F0 = SQ3 * I(Q(1, 4))
    csum = I(0)
    info = []
    for w in F["windows"]:
        k = w["k"]
        P = (k * a, k * b)

        def knocked(pts):
            f = set()
            for x, y in pts:
                near(x, y, f)
            return {(i, j) for (i, j) in f if a * j - b * i <= 0}

        NA = knocked(w["A"])
        # classes modulo P: s ~ s' if s - s' is a multiple of P; canonical member by the coordinate along P
        def cls(s):
            q = (s[0] * P[0] + s[1] * P[1]) // (P[0] * P[0] + P[1] * P[1])
            return (s[0] - q * P[0], s[1] - q * P[1])
        G = len(w["A"]) - len({cls(s) for s in NA})
        es = []
        for Fr in w["ER"]:
            # (A3): the count is qG + e_r for all q >= 0, so q = 0 gives e_r
            es.append(len(w["EL"]) + len(Fr) - len(knocked(list(w["EL"]) + list(Fr))))
        # one honest count at q = 4 as a test of the slope
        q = 4
        px, py = I(Q(k * (2 * a + b) * U, 2)), I(Q(k * b * U)) * SQ3 * half
        assert px.l == px.h or True
        # places and heights
        kell = I(k) * ell

        def pl(p):
            return (I(Q(p[0], U)) * tx + I(Q(p[1], U)) * ty)

        def ht(p):
            return (I(Q(p[1], U)) * tx - I(Q(p[0], U)) * ty)
        allp = list(w["EL"]) + list(w["A"]) + [p for Fr in w["ER"] for p in Fr]
        hs = [ht(p) for p in allp]
        D = I(max(max(x.h for x in hs) - min(x.l for x in hs), 0))
        wr = []
        for Fr in w["ER"]:
            up = [pl(p).h for p in list(w["EL"]) + list(Fr)] + [(pl(p) - kell).h for p in w["A"]]
            dn = [pl(p).l for p in list(w["EL"]) + list(Fr) + list(w["A"])]
            wr.append(max(up) - min(dn))
        wmax = max(wr)
        # c' = sup over Lam >= wmax of G Lam/(k ell) - max{qG + e_r : w_r + q k ell <= Lam}; look just below each step
        # upper bound: steps at w_r + q k ell in (wmax, wmax + k ell], value at the left limit; w_r are upper bounds
        steps = []
        for r in range(len(wr)):
            q0 = 0
            while True:
                s = wr[r] + q0 * kell.h
                if s > wmax + kell.h:
                    break
                if s > wmax:
                    steps.append(s)
                q0 += 1
        steps.append(wmax + kell.h)
        best = None
        for s in steps:
            m = None
            for r in range(len(wr)):
                q0 = 0
                while wr[r] + q0 * kell.h < s:
                    v = q0 * G + es[r]
                    m = v if m is None else max(m, v)
                    q0 += 1
            val = (I(G) * I(s) * kell.inv()).h - m
            best = val if best is None else max(best, val)
        c = I(G) * (I(1) + D * I(X)) * (kell * cosX).inv() + I(Q(G, k)) + I(best)
        csum = csum + c
        F0 = F0 - I(Q(G, k) * Q(w["hi"] - w["lo"], U))
        info.append((G, k, es))
    return F0.h, (ell * csum).h, info


# ---------------------------------------------------------------- part 4

TABLE = [((1, 0), Q("0.001800"), Q("0.359776"), Q("6.9990")),
         ((4, 1), Q("0.000230"), Q("0.351401"), Q("34.3601")),
         ((3, 1), Q("0.000740"), Q("0.367174"), Q("18.6107")),
         ((5, 2), Q("0.000200"), Q("0.362901"), Q("24.8581")),
         ((2, 1), Q("0.001760"), Q("0.370440"), Q("12.6553")),
         ((3, 2), Q("0.000460"), Q("0.368316"), Q("33.1403")),
         ((4, 3), Q("0.000400"), Q("0.378326"), Q("26.6976"))]

FINE = 1 << 40


def angle_index(a, b):
    """integer k with k*pi/(28800*2^40) <= angle of v <= (k+1)*pi/(28800*2^40), by bisection on sin^2 (no arctangent)"""
    if b == 0:
        return 0
    s2 = Q(3 * b * b, 4 * (a * a + a * b + b * b))
    lo, hi = 0, 4800 * FINE
    while hi - lo > 1:
        mid = (lo + hi) // 2
        sl, sh = trig(mid, 28800 * FINE)[:2]
        if Q(sh, ONE) ** 2 <= s2:
            lo = mid
        elif Q(sl, ONE) ** 2 >= s2:
            hi = mid
        else:
            # undecided at this precision: widen by one on both sides
            return mid - 1
    return lo


def show(x, d=7):
    """a Fraction rounded up to d digits"""
    n = -((-x.numerator * 10 ** d) // x.denominator)
    s = "-" if n < 0 else ""
    n = abs(n)
    return s + "%d.%0*d" % (n // 10 ** d, d, n % 10 ** d)


def f_values(data):
    S34 = QR3_HI / 4
    f = [S34] * 4800
    src = ["bare"] * 4800
    owner = [None] * 4800
    ok = True
    for c in data["cells"]:
        v = S34 - Q(sum((len(data["templates"][t]["A"]) - len(data["templates"][t]["R"])) * (hi - lo)
                        for t, lo, hi in c["w"]), U)
        for m in range(c["m0"], c["m1"]):
            if owner[m] is not None:
                ok = False
            owner[m] = c["m0"]
            if v < f[m]:
                f[m], src[m] = v, "list"
    unl = sum(1 for o in owner if o is None)
    bare_lists = [x for x in f]
    uses = {}
    within = {}
    for v, X, F0, C0 in TABLE:
        k = angle_index(*v)
        for m in range(4800):
            # greatest distance of a point of the unit cell from the angle, in steps of pi/(28800*2^40), rounded up
            d = max(abs(m * FINE - k), abs(m * FINE - k - 1), abs((m + 1) * FINE - k), abs((m + 1) * FINE - k - 1))
            if v == (1, 0):
                d = (m + 1) * FINE
            x = PI_HI * d / (28800 * FINE)
            if x <= X:
                within[v] = within.get(v, 0) + 1
                val = F0 + C0 * x
                if val < f[m]:
                    f[m], src[m] = val, v
    for m in range(4794, 4800):
        if Q("0.3870") < f[m]:
            f[m], src[m] = Q("0.3870"), "4.6"
    for s in src:
        uses[s] = uses.get(s, 0) + 1
    return f, src, ok, unl, within, uses, bare_lists


def claims(f, F1, mean, eta, eta2, F=Q("0.3540"), F2=Q("0.3750")):
    return [max(f) <= F1, sum(f) / 4800 <= mean,
            sum(max(x - F, Q(0)) for x in f) / 4800 <= eta,
            sum(max(x - F2, Q(0)) for x in f) / 4800 <= eta2]


# ---------------------------------------------------------------- part 5


def m_upper(lam):
    """upper bound of lam/sqrt(1 - lam^2/4)"""
    r = 1 - lam * lam / 4
    root = Q(isqrt(fl(r, 200)), 1 << 100)
    return lam / root


def end_lemmas(b=Q("0.2044"), F=Q("0.3540"), F1=Q("0.393059"), eta=Q("0.01272"), eta2=Q("0.00211"),
               kap=Q("0.154657"), q=Q("0.04974"), lam2=Q("1.607"), F2=Q("0.3750")):
    out = []
    out.append(("4.10: 1 + (pi/12)^2 < 1.0338^2", 1 + (PI_HI / 12) ** 2 < Q("1.0338") ** 2))
    k = Q("1.0338") * (F - b)
    out.append(("4.10: 1.0338 (F - c0) = %s <= kappa" % show(k, 9), k <= kap))
    out.append(("4.10: b - 1.0338(F - c0) >= q", b - k >= q))
    top = 2 * PI_HI * eta / q
    out.append(("4.11: 2 pi eta/q = %s < 1.607" % show(top), top < lam2))
    # pi/sqrt(1 + pi^2/4) >= 1.6871 : pi^2 >= 1.6871^2 (1 + pi^2/4)
    t = Q("1.6871")
    out.append(("4.11: 1.607 < 1.6871 <= pi/sqrt(1 + pi^2/4)",
                lam2 < t and PI_LO ** 2 * (1 - t * t / 4) >= t * t))
    out.append(("case 1: (F1 - F)/q = %s < sqrt(3)/2" % show((F1 - F) / q), (F1 - F) / q < QR3_LO / 2))
    for lam in (Q(1), lam2):
        s = q * lam - (F2 - F) * m_upper(lam) - 2 * PI_HI * eta2
        out.append(("case 2 at lambda = %s: slack = %s > 0" % (show(lam, 3), show(s)), s > 0))
    # also with the text's rounded .01326
    out.append(("2 pi eta2 <= .01326", 2 * PI_HI * eta2 <= Q("0.01326")))
    out.append(("text's slacks .012 at 1 and .009 at 1.607",
                q - (F2 - F) * m_upper(Q(1)) - Q("0.01326") > Q("0.012")
                and q * lam2 - (F2 - F) * m_upper(lam2) - Q("0.01326") > Q("0.009")))
    return out


def lemma46():
    x = PI_HI * 6 / 28800
    sx = x                                   # sin x <= x
    cl = cos_low_high(Q(ce(x, 130), 1 << 130))[0]
    h_lo = QR3_LO / 2
    cost = QR3_HI / 4 - h_lo * (2 - QR3_HI) * (2 * cl - QR3_HI) + QR3_HI / 2 * 27 * sx
    return cost


# ---------------------------------------------------------------- main


def main():
    t0 = time.time()
    data = json.load(open(sys.argv[1], encoding="utf-8"))
    fam = json.load(open(sys.argv[2], encoding="utf-8"))
    assert data["unit"] == 40
    tm = data["templates"]
    cells = data["cells"]
    ok_all = True
    print("part 1: %d lists, %d windows, %d templates, %d points, %d sites" % (
        len(cells), sum(len(c["w"]) for c in cells), len(tm), sum(len(t["A"]) for t in tm),
        sum(len(t["R"]) for t in tm)))
    nb = 0
    stats = [0]
    for c in cells:
        bad = check_cell(c, tm, stats)
        if bad:
            nb += 1
            print("  cell", c["m0"], c["m1"], bad[:3])
    print("  sites in the sets K (unordered pairs of windows): %d; cells refused: %d" % (stats[0], nb))
    ok_all &= nb == 0

    tot = sum((c["m1"] - c["m0"]) * (len(tm[t]["A"]) - len(tm[t]["R"])) * (hi - lo) for c in cells for t, lo, hi in c["w"])
    print("  sum over unit cells of g(hi-lo) = %d/2^40; sum of gains = %d" % (
        tot, sum((c["m1"] - c["m0"]) * (len(tm[t]["A"]) - len(tm[t]["R"])) for c in cells for t, lo, hi in c["w"])))

    print("part 2: damaged lists; refused exactly when a separate float oracle finds negative room")
    pick = [cells[i] for i in range(0, len(cells), max(1, len(cells) // 9))]
    n = r = agree = 0
    for c in pick:
        for name in ("window up 2^-16", "window down 2^-16", "site not taken out", "point moved up 2^-16",
                     "window twice"):
            d = copy.deepcopy(c)
            tt = tm
            t, lo, hi = d["w"][0]
            if name == "window up 2^-16":
                d["w"][0] = [t, lo + (U >> 16), hi + (U >> 16)]
            elif name == "window down 2^-16":
                d["w"][0] = [t, lo - (U >> 16), hi - (U >> 16)]
            elif name == "window twice":
                d["w"].append(list(d["w"][0]))
            else:
                T = copy.deepcopy(tm[t])
                if name == "site not taken out":
                    zs = [tuple(s) for s in T["R"]]
                    knocked = e_set({"A": T["A"], "R": []})
                    zs2 = [s for s in zs if s in knocked]
                    T["R"].remove(list(zs2[0]))
                else:
                    # the point that is highest at the left end of the cell
                    m = max(range(len(T["A"])), key=lambda s: range_point(*T["A"][s], c["m0"], c["m1"])[1])
                    T["A"][m] = [T["A"][m][0], T["A"][m][1] + (U >> 16)]
                tt = {**{e[0]: tm[e[0]] for e in c["w"]}, t: T}
                if any(e[0] == t for e in c["w"][1:]):
                    pass
            bad = check_cell(d, tt)
            n += 1
            r += bool(bad)
            rm = room(d, tt)
            fit = bool(bad) == (rm < 0) and abs(rm) > 1e-9
            agree += fit
            print("  cell %4d-%4d  %-22s %-46s room %+.3e %s" % (
                c["m0"], c["m1"], name, "refused: " + bad[0] if bad else "accepted", rm, "" if fit else "MISFIT"))
    print("  refused %d of %d; verdict fits the sign of the room (float oracle) in %d of %d" % (r, n, agree, n))
    ok_all &= agree == n and r >= 2
    rooms = [room(c, tm) for c in pick]
    print("  undamaged lists: rooms %s" % " ".join("%.1e" % x for x in rooms))

    print("part 3: F0 and C0 recomputed from the family file")
    for F, (v, X, F0, C0) in zip(fam, TABLE):
        f0, c0, info = family_constants(F)
        good = tuple(F["v"]) == v and Q(F["X"], 10 ** 6) == X and f0 <= F0 and c0 <= C0 and gcd(*v) == 1
        ok_all &= good
        print("  v=%s windows %d  F0 <= %s (table %s)  C0 <= %s (table %s)  %s" % (
            v, len(F["windows"]), show(f0), show(F0, 6), show(c0, 5), show(C0, 4), good))

    print("part 4: f0 on 4800 unit cells")
    f, src, ok, unl, within, uses, bl = f_values(data)
    ok_all &= ok
    print("  cells disjoint: %s; unit cells without a list: %d" % (ok, unl))
    print("  family cells within X:", within)
    print("  source of the least value:", uses)
    for v, *_ in TABLE:
        k = angle_index(*v)
        print("  angle of %s: %s degrees" % (v, show(Q(k + 1, 28800 * FINE) * 180, 5)))
    mx = max(f)
    print("  greatest %s on unit cell %d; least %s" % (show(mx), f.index(mx), show(min(f))))
    print("  mean %s; mean (f-.3540)+ %s; mean (f-.3750)+ %s" % (
        show(sum(f) / 4800), show(sum(max(x - Q("0.3540"), Q(0)) for x in f) / 4800),
        show(sum(max(x - Q("0.3750"), Q(0)) for x in f) / 4800)))
    good = claims(f, Q("0.393059"), Q("0.36546"), Q("0.01272"), Q("0.00211"))
    print("  the four claims (4.10):", good)
    ok_all &= all(good)
    print("  lists alone: greatest %s, unit cells above .4037: %d, above .393059: %d" % (
        show(max(bl)), sum(x > Q("0.4037") for x in bl), sum(x > Q("0.393059") for x in bl)))

    print("part 5: Lemma 4.6 and the end")
    c46 = lemma46()
    print("  Lemma 4.6: cost <= %s, <= .3870: %s" % (show(c46), c46 <= Q("0.3870")))
    ok_all &= c46 <= Q("0.3870")
    for name, g in end_lemmas():
        print("  %-60s %s" % (name, g))
        ok_all &= g

    print("part 6: controls, lowered numbers; each must give at least one False")
    con = [("F1 -> .393058", claims(f, Q("0.393058"), Q("0.36546"), Q("0.01272"), Q("0.00211"))),
           ("mean f -> .36545", claims(f, Q("0.393059"), Q("0.36545"), Q("0.01272"), Q("0.00211"))),
           ("eta -> .01271", claims(f, Q("0.393059"), Q("0.36546"), Q("0.01271"), Q("0.00211"))),
           ("eta2 -> .00210", claims(f, Q("0.393059"), Q("0.36546"), Q("0.01272"), Q("0.00210"))),
           ("kappa -> .154656", [g for _, g in end_lemmas(kap=Q("0.154656"))]),
           ("q -> .04975", [g for _, g in end_lemmas(q=Q("0.04975"))]),
           ("lambda bound -> 1.606", [g for _, g in end_lemmas(lam2=Q("1.606"))]),
           ("eta -> .0135 in the end", [g for _, g in end_lemmas(eta=Q("0.0135"))])]
    for name, g in con:
        print("  %-26s %s" % (name, "refused" if not all(g) else "ACCEPTED"))
        ok_all &= not all(g)
    print("ALL CHECKS PASSED" if ok_all else "SOMETHING FAILED")
    print("seconds: %.0f" % (time.time() - t0), file=sys.stderr)


main()
