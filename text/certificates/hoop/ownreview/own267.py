"""Referee sk267's own checker of a certificate (written before opening verify.py or check_sk263.py).

Checks, on every cell of a file, the conditions (T), (W1), (W2) of E-77 section 3.2 and the structure Theorem C needs.

Exactness
- Added points and window ends are integers over 2^40. A site is (i + j/2, j h), h = sqrt(3)/2.
- "dist(point, site) < 1" is decided EXACTLY: with d = point, dist^2 - 1 = P - sqrt(3) * dy * j, where
  P = (dx - i - j/2)^2 + dy^2 + 3 j^2/4 - 1 is dyadic; the sign of P - Q sqrt(3) follows from integer squares.
  So E(T) and K(T1,T2) are the exact sets, not supersets.
- Range of f(phi) = <v, n(phi)> on a cell [a, b]: f is sinusoidal, f' = <v, (cos, -sin)>. If f' has one certified sign at both ends
  (a cell is far shorter than pi, so f' has at most one zero there, and equal strict signs at the ends mean no zero), the range is
  spanned by the end values. Otherwise +-|v| is put into the range on both sides as is needed (upper |v| if f may be positive,
  lower -|v| if f may be negative): a superset, always valid.
- sin, cos of m pi/28800: integers with F fractional bits, enclosed outward; pi by Machin with a remainder bound, sin and cos
  by Taylor with the next term as the remainder bound (alternating, decreasing terms for x < 1).
- Everything else is Python integer arithmetic. No float decides anything (floats only choose which candidate sites to test, on a
  block proved wide enough, and format prints).

Usage: python -X utf8 -B own267.py CERT [--procs 4] [--control NAME]
Controls (each must FAIL): move, longhi, longlo, dropsite, double, dupcell; 'none' is the plain run.
"""
import argparse, hashlib, json, math, sys
from fractions import Fraction
from multiprocessing import Pool

U = 40                  # unit of the file
ONE = 1 << U
F = 120                 # fractional bits of sin, cos and h
FONE = 1 << F
N = 28800


# ---------- constants with outward rounding ----------
def atan_inv(q, bits):
    """[lo, hi] integers enclosing 2^bits * arctan(1/q); every floor costs < 1 per term, the tail is below the next term"""
    t = (1 << bits) // q
    s, k, n = 0, 0, 0
    q2 = q * q
    while t:
        s += (t // (2 * k + 1)) * (1 if k % 2 == 0 else -1)
        t //= q2
        k += 1
    err = 3 * k + 5     # floors of t (each < 2 after division) and of the quotient, plus the tail
    return s - err, s + err


GB = F + 40
a_lo, a_hi = atan_inv(5, GB)
b_lo, b_hi = atan_inv(239, GB)
PI_LO, PI_HI = 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo   # over 2^GB
assert Fraction(314159265358979, 10**14) < Fraction(PI_LO, 1 << GB) < Fraction(PI_HI, 1 << GB) < Fraction(314159265358980, 10**14)

SR3 = math.isqrt(3 << (2 * F))          # floor(2^F sqrt 3)
H_LO, H_HI = SR3 // 2, SR3 // 2 + 1     # 2^F h


def sincos(m):
    """((slo, shi), (clo, chi)) over 2^F enclosing sin, cos of m pi / 28800, 0 <= m <= 4800"""
    def series(x, start):
        # exact partial sum of the alternating series in Fractions, x a Fraction in [0, 0.53]
        term = Fraction(1) if start == 0 else x
        s, k = Fraction(0), start
        lim = Fraction(1, 1 << (F + 8))
        sign = 1
        while term > lim:
            s += sign * term
            sign = -sign
            term = term * x * x / ((k + 1) * (k + 2))
            term = Fraction(-((-term.numerator << (GB)) // term.denominator), 1 << GB)   # round up: still a bound
            k += 2
        return s, term * 2 + Fraction(40, 1 << GB)   # tail plus the effect of rounding up the terms (each < 2^-GB, < 40 of them)
    xlo, xhi = Fraction(PI_LO * m, N << GB), Fraction(PI_HI * m, N << GB)
    xlo = Fraction((xlo.numerator << GB) // xlo.denominator, 1 << GB)
    xhi = Fraction(-((-xhi.numerator << GB) // xhi.denominator), 1 << GB)
    s1, e1 = series(xlo, 1)
    s2, e2 = series(xhi, 1)
    c1, f1 = series(xhi, 0)
    c2, f2 = series(xlo, 0)
    fl = lambda q: (q.numerator << F) // q.denominator
    ce = lambda q: -((-q.numerator << F) // q.denominator)
    out = (max(fl(s1 - e1), 0), ce(s2 + e2)), (fl(c1 - f1), min(ce(c2 + f2), FONE))
    for lo, hi in out:
        assert 0 <= lo <= hi and hi - lo <= 16, (m, hi - lo)
    # an independent consistency test: sin^2 + cos^2 = 1 within the enclosure
    (sl, sh), (cl, ch) = out
    assert sl * sl + cl * cl <= FONE * FONE <= sh * sh + ch * ch
    return out


def imul(lo, hi, k):
    return (lo * k, hi * k) if k >= 0 else (hi * k, lo * k)


def cell_consts(m):
    """per end: enclosures (2^F scale) of the values and the derivative of <e, n> for e = (1,0) and for e = (1/2, h)"""
    out = []
    for q in (m, m + 1):
        (sl, sh), (cl, ch) = SC[q]
        # u1 = sin, u2 = sin/2 + h cos ; d1 = cos, d2 = cos/2 - h sin
        hcl, hch = (H_LO * cl) >> F, ((H_HI * ch) >> F) + 1
        hsl, hsh = (H_LO * sl) >> F, ((H_HI * sh) >> F) + 1
        u2 = (sl // 2 + hcl, (sh + 1) // 2 + hch)
        d2 = (cl // 2 - hsh, (ch + 1) // 2 - hsl)
        out.append(((sl, sh), (cl, ch), u2, d2))
    return out


def rng(vals, ders, norm_hi):
    """superset [lo, hi] of the range of f on the cell from the enclosures of f and f' at the two ends"""
    lo = min(vals[0][0], vals[1][0])
    hi = max(vals[0][1], vals[1][1])
    same = (ders[0][0] > 0 and ders[1][0] > 0) or (ders[0][1] < 0 and ders[1][1] < 0)
    if not same:
        # an extremum may lie inside: a maximum has value +|v|, a minimum -|v|
        if hi > 0:
            hi = max(hi, norm_hi)
        if lo < 0:
            lo = min(lo, -norm_hi)
        if hi <= 0 or lo >= 0:
            # f does not change sign at the ends; f'' = -f, so an interior extremum is a max where f > 0, a min where f < 0
            pass
    return lo, hi


def range_site(C, i, j):
    """<(i + j/2, j h), n(phi)> over the cell, scale 2^F"""
    vals, ders = [], []
    for (s, c, u2, d2) in C:
        a, b = imul(*s, i), imul(*u2, j)
        vals.append((a[0] + b[0], a[1] + b[1]))
        a, b = imul(*c, i), imul(*d2, j)
        ders.append((a[0] + b[0], a[1] + b[1]))
    nrm = (math.isqrt((i * i + i * j + j * j) << (2 * F)) + 1) if (i or j) else 0
    return rng(vals, ders, nrm)


def range_point(C, X, Y):
    """<(X, Y)/2^40, n(phi)> over the cell, scale 2^(F + 40)"""
    vals, ders = [], []
    for (s, c, _, _) in C:
        a, b = imul(*s, X), imul(*c, Y)
        vals.append((a[0] + b[0], a[1] + b[1]))
        a, b = imul(*c, X), imul(*s, -Y)
        ders.append((a[0] + b[0], a[1] + b[1]))
    nrm = math.isqrt((X * X + Y * Y) << (2 * F)) + 1
    return rng(vals, ders, nrm)


# ---------- exact site tests ----------
def near_sites(X, Y):
    """exactly the sites (i, j) with |(X, Y)/2^40 - site| < 1"""
    out = []
    # |Y/2^40 - j h| < 1 gives |j - y/h| < 2/sqrt 3 < 1.16; scan floor - 1 .. floor + 2 around a float of y/h (error far below 0.1)
    j0 = math.floor(Y / ONE / 0.8660254037844386)
    for j in range(j0 - 1, j0 + 3):
        # |x - j/2 - i| < 1: i in {floor, floor + 1}, with one more on each side
        num = 2 * X - j * ONE                     # 2^41 (x - j/2)
        i0 = num // (2 * ONE)
        for i in range(i0 - 1, i0 + 3):
            t = num - 2 * i * ONE                 # 2^41 (x - i - j/2)
            # 2^82 (dist^2 - 1) = t^2 + 4 Y^2 + 3 j^2 2^80 - 2^82 - 4 sqrt3 j Y 2^40
            P = t * t + 4 * Y * Y + ((3 * j * j) << (2 * U)) - (1 << (2 * U + 2))
            Q = 4 * j * Y * ONE
            # is P - Q sqrt3 < 0 ?
            if P < 0:
                neg = Q >= 0 or P * P > 3 * Q * Q
            else:
                neg = Q > 0 and 3 * Q * Q > P * P
            if neg:
                out.append((i, j))
    return out


# ---------- state shared by the workers ----------
TPL = None
SC = None


def init(tpl, sc):
    global TPL, SC
    TPL, SC = tpl, sc


ECACHE, KCACHE = {}, {}


def E_of(t):
    if t not in ECACHE:
        Z, A = TPL[t]
        ECACHE[t] = sorted({q for a in A for q in near_sites(*a)} - Z)
    return ECACHE[t]


def K_of(t1, t2):
    if (t1, t2) not in KCACHE:
        if len(KCACHE) > 4000:
            KCACHE.clear()
        s = set()
        for (x1, y1) in TPL[t1][1]:
            for (x2, y2) in TPL[t2][1]:
                s.update(near_sites(x1 - x2, y1 - y2))
        KCACHE[t1, t2] = sorted(s)
    return KCACHE[t1, t2]


def check_template(t):
    Z, A = TPL[t]
    bad = []
    if len(A) - len(Z) < 1:
        bad.append(("T gain", t))
    for p in range(len(A)):
        for q in range(p):
            if (A[p][0] - A[q][0]) ** 2 + (A[p][1] - A[q][1]) ** 2 < ONE * ONE:
                bad.append(("T dist", t, q, p))
    return bad


def check_cell(arg):
    m, w = arg
    C = cell_consts(m)
    bad, npairs, nvec = [], 0, 0
    SH = F - U + U      # a depth LO (2^-40) in scale 2^F is LO << (F - 40)
    up = F - U
    slack = None        # least certified slack, in units of 2^-F
    for k, (t, lo, hi) in enumerate(w):
        if not (0 <= lo < hi):
            bad.append(("W1 order", m, k))
        for a in TPL[t][1]:
            _, top = range_point(C, *a)             # scale 2^(F+40)
            sl = (lo << F) - top
            if sl < 0:
                bad.append(("W1 a", m, k, a))
            s2 = sl >> U
            slack = s2 if slack is None else min(slack, s2)
        for e in E_of(t):
            bot, _ = range_site(C, *e)
            sl = bot - (hi << up)
            if sl < 0:
                bad.append(("W1 e", m, k, e))
            slack = min(slack, sl)
    rs = {}
    for k1, (t1, lo1, hi1) in enumerate(w):
        for k2, (t2, lo2, hi2) in enumerate(w):
            npairs += 1
            for c in K_of(t1, t2):
                if k1 == k2 and c == (0, 0):
                    continue
                nvec += 1
                if c not in rs:
                    rs[c] = range_site(C, *c)
                smin, smax = rs[c]
                s1 = ((lo2 - hi1) << up) + smin          # hi1 - smin <= lo2
                s2 = ((lo1 - hi2) << up) - smax          # lo1 - smax >= hi2
                sl = max(s1, s2)
                if sl < 0:
                    bad.append(("W2", m, k1, k2, c))
                slack = min(slack, sl)
    return bad, npairs, nvec, slack


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--procs", type=int, default=4)
    ap.add_argument("--control", default="none")
    ap.add_argument("--every", type=int, default=1, help="check every k-th cell only (controls)")
    a = ap.parse_args()
    raw = open(a.cert, "rb").read()
    print("sha256", hashlib.sha256(raw).hexdigest())
    d = json.loads(raw)
    assert set(d) == {"unit", "templates", "cells"} and d["unit"] == U, sorted(d)
    tpl = []
    dupZ = 0
    for T in d["templates"]:
        assert set(T) == {"R", "A"}
        assert all(type(v) is int for p in T["R"] + T["A"] for v in p) and all(len(p) == 2 for p in T["R"] + T["A"])
        Z = {tuple(p) for p in T["R"]}
        dupZ += len(T["R"]) - len(Z)
        tpl.append((Z, [tuple(p) for p in T["A"]]))
    cells = []
    for c in d["cells"]:
        assert set(c) == {"m0", "m1", "w"}
        assert all(len(w) == 3 and all(type(v) is int for v in w) and 0 <= w[0] < len(tpl) for w in c["w"])
        cells.append([c["m0"], c["m1"], [tuple(w) for w in c["w"]]])

    # controls: one small damage each, in one cell near the middle of the file
    if a.control != "none":
        mid = next(c for c in cells[len(cells) // 2:] if len(c[2]) >= 2)
        t, lo, hi = mid[2][0]
        if a.control == "move":            # one added point 10^-3 up
            Z, A = tpl[t]
            n = max(range(len(A)), key=lambda q: A[q][1])
            B = list(A)
            B[n] = (A[n][0], A[n][1] + ONE // 1000)
            tpl.append((Z, B))
            mid[2][0] = (len(tpl) - 1, lo, hi)
        elif a.control in ("longhi", "longlo"):
            # the least lengthening, in steps of 2^-10, 2^-12, ... is found by bisection outside; here one step of 2^-10
            step = ONE >> 10
            mid[2][0] = (t, lo, hi + step) if a.control == "longhi" else (t, lo - step, hi)
        elif a.control == "dropsite":
            Z, A = tpl[t]
            q = min(Z, key=lambda s: (s[0] * s[0] + s[0] * s[1] + s[1] * s[1], s))
            tpl.append((Z - {q}, A))
            mid[2][0] = (len(tpl) - 1, lo, hi)
        elif a.control == "double":
            mid[2].append(mid[2][0])
        elif a.control == "dupcell":
            cells.append([mid[0], mid[1], list(mid[2])])
        else:
            sys.exit("unknown control")
        cells = [mid] + ([cells[-1]] if a.control == "dupcell" else [])
        print("control", a.control, "in cell", mid[0])

    bad = []
    # structure: every cell is one step wide, in [0, 30 degrees], and no index occurs twice (Lemma 8 (d) needs one list per cell)
    ms = [c[0] for c in cells]
    for m0, m1, w in cells:
        if m1 != m0 + 1 or not 0 <= m0 <= 4799:
            bad.append(("cell", m0, m1))
    if len(set(ms)) != len(ms):
        bad.append(("cell index twice", len(ms) - len(set(ms))))
    used = sorted({w[0] for c in cells for w in c[2]})
    S = G = 0
    maxhi = maxa2 = 0
    minlo = None
    for _, _, w in cells:
        for t, lo, hi in w:
            g = len(tpl[t][1]) - len(tpl[t][0])
            S += g * (hi - lo)
            G += g
            maxhi = max(maxhi, hi)
            minlo = lo if minlo is None else min(minlo, lo)
    for t in used:
        for x, y in tpl[t][1]:
            maxa2 = max(maxa2, x * x + y * y)
    sc = [sincos(m) for m in range(4801)]
    assert sc[4800][0][0] <= FONE // 2 <= sc[4800][0][1] and sc[0] == ((0, sc[0][0][1]), (sc[0][1][0], FONE))
    np = nv = 0
    slack = None
    work = [(m0, w) for m0, _, w in cells if 0 <= m0 <= 4799][::a.every]
    with Pool(a.procs, init, (tpl, sc)) as P:
        for b in P.imap_unordered(check_template, used, 50):
            bad += b
        for b, x, y, s in P.imap_unordered(check_cell, work, 8):
            bad += b
            np += x
            nv += y
            if s is not None:
                slack = s if slack is None else min(slack, s)
    rm2 = max(maxa2, maxhi * maxhi)                         # (2^40 r)^2
    r6 = math.isqrt((rm2 * 10**12) >> (2 * U)) + 1          # ceil-safe millionths
    miss = [m for m in range(4800) if m not in set(ms)]
    empty = [c[0] for c in cells if not c[2]]
    kinds = {}
    for b in bad:
        kinds[b[0]] = kinds.get(b[0], 0) + 1
    print("cells", len(cells), "checked", len(work), "| missing", miss[:12], len(miss), "| empty lists", empty[:8], len(empty))
    print("windows", sum(len(c[2]) for c in cells), "| templates used", len(used), "of", len(tpl), "| repeated removed sites", dupZ)
    print("most windows in a cell", max(len(c[2]) for c in cells), "| largest |A|", max(len(tpl[t][1]) for t in used),
          "| gains", {g: sum(1 for t in used if len(tpl[t][1]) - len(tpl[t][0]) == g) for g in range(0, 9)})
    print("ordered pairs of entries", np, "| conflict vectors checked", nv)
    print("S =", S, "/ 2^40 =", Fraction(S, ONE), "~ %.9f" % (S / ONE), "| G =", G)
    print("r <= %d.%06d (rounded up); largest hi ~ %.6f; least lo ~ %.6f" % (r6 // 10**6, r6 % 10**6, maxhi / ONE, minlo / ONE))
    print("least certified slack over all conditions ~ %.3e" % (slack / FONE))
    print("FAILED CHECKS:", len(bad), kinds)
    for b in bad[:6]:
        print("  ", b)


if __name__ == "__main__":
    main()
