"""Referee sk280: hypotheses (A1) to (A5) of Lemma W, F0, C and the 4800 cells, written from LEMMA_W.md's text and walls.json only.
Method: a number r + c*sqrt3 with integers r, c has its sign read off isqrt(3 c^2) (c*sqrt3 is irrational for c != 0), so every distance is decided exactly.
Lengths that hold a second root (|v|) are kept as integer intervals in units of 2^-300; every comparison there asserts that the intervals are apart, else it counts as failed.
Sites lost are found by brute force: all sites in a box round every point of the run, for every q from 0 to QMAX; the slope for larger q is checked by the class argument of section 5 with my own S.
usage: sk280_exact.py <walls.json> <cert.json>"""
import json
import sys
from fractions import Fraction as Fr
from math import isqrt

Q = 2 ** 40
B = 300                                         # interval unit 2^-B
ONE = 1 << B


def sgn(r, c):
    """sign of r + c*sqrt3, r and c integers"""
    if c == 0:
        return (r > 0) - (r < 0)
    k = isqrt(3 * c * c)                        # k < |c| sqrt3 < k + 1
    if c > 0:
        return 1 if r + k >= 0 else -1          # r > -|c|sqrt3  <=>  r >= -k
    return 1 if r > k else -1


def cmp1(dx, dy, m, j):
    """sign of |d - s|^2 - 1, d = (dx, dy)/Q, s the lattice vector (m/2, j sqrt3/2)"""
    r = (2 * dx - m * Q) ** 2 + 4 * dy * dy + 3 * j * j * Q * Q - 4 * Q * Q
    return sgn(r, -4 * dy * j * Q)


class I:
    """interval [a, b] * 2^-B with integer ends"""
    __slots__ = ("a", "b")

    def __init__(s, a, b=None):
        s.a, s.b = a, (a if b is None else b)

    @staticmethod
    def fr(x):
        x = Fr(x)
        n = x.numerator << B
        return I(n // x.denominator, -((-n) // x.denominator))

    def __add__(s, o):
        o = o if isinstance(o, I) else I.fr(o)
        return I(s.a + o.a, s.b + o.b)
    __radd__ = __add__

    def __neg__(s):
        return I(-s.b, -s.a)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, I) else I.fr(o)))

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        o = o if isinstance(o, I) else I.fr(o)
        p = [s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b]
        return I(min(p) >> B, -((-max(p)) >> B))
    __rmul__ = __mul__

    def inv(s):
        assert s.a > 0
        n = 1 << (2 * B)
        return I(n // s.b, -((-n) // s.a))

    def __truediv__(s, o):
        return s * (o if isinstance(o, I) else I.fr(o)).inv()

    def lo(s):
        return Fr(s.a, ONE)

    def hi(s):
        return Fr(s.b, ONE)


def root(n):
    k = isqrt(n << (2 * B))
    return I(k, k if k * k == n << (2 * B) else k + 1)


def lt(x, y):
    """certainly x < y"""
    return x.b < y.a


def le(x, y):
    return x.b <= y.a


def hull(xs):
    return I(max(x.a for x in xs), max(x.b for x in xs)), I(min(x.a for x in xs), min(x.b for x in xs))


R3 = root(3)
H = R3 * Fr(1, 2)


def up(x, d=6):
    x = Fr(x)
    n = -((-x.numerator * 10 ** d) // x.denominator)
    return "%d.%0*d" % (n // 10 ** d, d, n % 10 ** d)


def sin_cos_tan(X):
    """rational brackets for 0 < X < 1/100"""
    s_lo, s_hi = X - X ** 3 / 6, X
    c_lo, c_hi = 1 - X * X / 2, 1 - X * X / 2 + X ** 4 / 24
    return s_lo, s_hi, c_lo, c_hi, s_lo / c_hi, s_hi / c_lo


def lost(points, a, b):
    """sites (i, j) of level a j - b i <= 0 nearer than 1 to one of the points; a point is (x, y, n): (x, y)/Q + n v"""
    out = set()
    for x, y, n in points:
        # search box round (x, y)/Q, then translate by n v
        j0 = round(y / Q / 0.8660254037844386)
        for j in range(j0 - 3, j0 + 4):
            i0 = round(x / Q - j / 2)
            for i in range(i0 - 3, i0 + 4):
                if cmp1(x, y, 2 * i + j, j) < 0 and a * (j + n * b) - b * (i + n * a) <= 0:
                    out.add((i + n * a, j + n * b))
    return out


def run(E, A, F, q, k):
    return [(x, y, 0) for x, y in E] + [(x, y, j * k) for j in range(q) for x, y in A] + [(x, y, q * k) for x, y in F]


def family(f, say=print, extra=0):
    """returns (F0 upper, C upper, X) or raises AssertionError"""
    a, b = f["v"]
    X = Fr(f["X"], 10 ** 6)
    from math import gcd
    assert gcd(a, b) == 1 and 0 < X < Fr(1, 100)
    s_lo, s_hi, c_lo, c_hi, t_lo, t_hi = sin_cos_tan(X)
    L2 = a * a + a * b + b * b
    ell = root(L2)
    s = H / ell
    vm, vj = 2 * a + b, b                                    # v = (vm/2, vj sqrt3/2)

    def along(x, y):                                         # <z, t>
        return (I.fr(Fr(vm * x, 2 * Q)) + R3 * Fr(vj * y, 2 * Q)) / ell

    def height(x, y):                                        # <z, n>, n = (-vj sqrt3/2, vm/2)/ell
        return (I.fr(Fr(vm * y, 2 * Q)) - R3 * Fr(vj * x, 2 * Q)) / ell

    F0, C, last, deep = R3 * Fr(1, 4), I.fr(0), I.fr(0), Fr(0)
    for w in f["windows"]:
        k, E, A, FF = w["k"], w["EL"], w["A"], w["ER"]
        lo, hi = Fr(w["lo"], Q), Fr(w["hi"], Q)
        assert k >= 1 and len(A) >= 1 and len(FF) >= 1
        # (A2)
        allp = [p for S in [E, A] + FF for p in S]
        hs = [height(*p) for p in allp]
        for h_ in hs:
            assert h_.b <= I.fr(lo).a, "A2"
        # (A1): pairs of points up to shifts by n P
        def far(S, T, n0, same):
            """every point of S against every point of T + nP, n >= n0"""
            for ip, p in enumerate(S):
                for iq, q in enumerate(T):
                    n = n0
                    while True:
                        if not (same and n == 0 and ip == iq):
                            dx, dy = p[0] - q[0], p[1] - q[1]
                            assert cmp1(dx, dy, n * k * vm, n * k * vj) >= 0, "A1 %s %s %d" % (p, q, n)
                        n += 1
                        if S is T and S is not A:
                            break                            # E and F_r occur once in a run
                        if n * k * ((L2 * 10 ** 6) and isqrt(L2 * 10 ** 6)) * Q > 1000 * (2 * Q + abs(p[0] - q[0]) + abs(p[1] - q[1])):
                            break                            # |nP| >= 2 + |d|: nothing nearer from here on
        far(E, E, 0, True)
        far(A, A, 0, True)
        far(E, A, 0, False)
        for F in FF:
            far(F, F, 0, True)
            far(E, F, 0, False)
            far(A, F, 1, False)
        # (A3)
        LE = lost([(x, y, 0) for x, y in E], a, b)
        LA = lost([(x, y, 0) for x, y in A], a, b)

        def cls(site):                                       # class mod P and index
            i, j = site
            n = (i // (k * a))
            return (i - n * k * a, j - n * k * b), n
        gains, G = [], None
        for F in FF:
            LF = lost([(x, y, 0) for x, y in F], a, b)
            idx = {}
            for S in (LE, LA, LF):
                for st in S:
                    c, n = cls(st)
                    idx.setdefault(c, []).append(n)
            S = max(max(v) - min(v) for v in idx.values())
            slope = len(A) - len({cls(st)[0] for st in LA})
            vals = [len(E) + q * len(A) + len(F) - len(lost(run(E, A, F, q, k), a, b)) for q in range(S + 5 + extra)]
            G = slope if G is None else G
            assert G == slope >= 1, "A3 slope %d" % slope
            assert all(vals[q] == vals[0] + q * G for q in range(len(vals))), "A3 not linear %s" % vals
            gains.append(vals[0])
        # (A4)
        aE, aA = [along(*p) for p in E], [along(*p) for p in A]
        W = []
        for F in FF:
            aF = [along(*p) for p in F]
            top = max([x.b for x in aE] + [x.b - (k * ell).a for x in aA] + [x.b for x in aF])     # right ends less q k ell, q >= 0 (E at q = 0, A at j = q - 1)
            bot = min([x.a for x in aE] + [x.a for x in aA] + [x.a for x in aF])
            W.append(max(0, top - bot))
        W = [I(x) for x in W]
        wmax = I(max(x.b for x in W))
        D = I(max(max(x.b for x in hs) - min(x.a for x in hs), 0))
        # (A5)
        assert 0 <= lo < hi and le(last, I.fr(lo)), "A5 order"
        assert le(I.fr(hi) + I.fr(t_hi), s), "A5 last"
        last = I.fr(hi)
        need = (wmax + k * ell + ell + 1 + D * X) / I.fr(c_lo)
        assert le(need, I.fr((hi - lo) / t_hi)), "A5 room"
        # c' = sup over L >= wmax of G L/(k ell) - best(L); reached just below a breakpoint in (wmax, wmax + k ell]
        P = k * ell
        pts = [(w_ + q * P, q * G + e) for w_, e in zip(W, gains) for q in range(0, 400) if q <= 2 + (wmax.b // P.a)]
        cp = None
        for bp, _ in pts:
            if bp.b <= wmax.a:
                continue
            best = max((g for (x, g) in pts if x.b < bp.a), default=None)
            if best is None:
                continue
            v = bp * Fr(G) / P - best
            if bp.a > (wmax + P).b:                          # beyond one period: only repeats
                continue
            cp = v.hi() if cp is None else max(cp, v.hi())
        ci = Fr(G) * (1 + (D * X).hi()) / (P.lo() * c_lo) + Fr(G, k) + cp
        F0 = F0 - Fr(G, k) * (hi - lo)
        C = C + ell * ci
        deep = max(deep, hi + max(0, -min(x.lo() for x in hs)) + Fr(101, 100))
        say("   k %d G %d e %s lo %.6f hi %.6f |A| %d |E| %d |F_r| %s  w %.4f D %.4f c' %.5f c_i %.5f" % (
            k, G, gains, lo, hi, len(A), len(E), [len(F) for F in FF], wmax.hi(), D.hi(), cp, ci))
    say("v = (%d,%d): F0 <= %s, C <= %s, X = %s, depth %s" % (a, b, up(F0.hi()), up(C.hi(), 4), X, up(deep, 3)))
    return F0.hi(), C.hi(), X, (a, b)


def atan_br(x, n=80):
    """bracket of atan of a rational 0 < x < 1 by the alternating series"""
    s, p = Fr(0), x
    for i in range(n):
        s += (-1) ** i * p / (2 * i + 1)
        p *= x * x
    return min(s, s + (-1) ** n * p / (2 * n + 1)), max(s, s + (-1) ** n * p / (2 * n + 1))


def main():
    fams = [family(f) for f in json.load(open(sys.argv[1]))]
    a1, a2 = atan_br(Fr(1, 5)), atan_br(Fr(1, 239))
    pi_lo, pi_hi = 16 * a1[0] - 4 * a2[1], 16 * a1[1] - 4 * a2[0]
    assert 0 < pi_hi - pi_lo < Fr(1, 10 ** 60)
    J = json.load(open(sys.argv[2]))
    assert J["unit"] == 40
    sm = [0] * 4800
    for cell in J["cells"]:
        for t, lo, hi in cell["w"]:
            T = J["templates"][t]
            sm[cell["m0"]] += (len(T["A"]) - len(T["R"])) * (hi - lo)
    q3 = (R3 * Fr(1, 4)).hi()
    f = [q3 - Fr(x, Q) for x in sm]
    print("certificate: gain sum %d, largest f %s, mean %s, cells above .4000: %d" % (sum(sm), up(max(f)), up(sum(f) / 4800), sum(x > Fr(2, 5) for x in f)))
    g = list(f)
    src = ["cert"] * 4800
    for m in range(4794, 4800):
        if Fr(364, 1000) < g[m]:
            g[m], src[m] = Fr(364, 1000), "WALL30"
    lo_pi, hi_pi = pi_lo / 28800, pi_hi / 28800
    left = []
    for F0, C, X, (a, b) in fams:
        # direction of v: tan = b sqrt3/(2a + b); decimals of the bracket cut to keep the fractions small
        if b:
            tl = Fr(isqrt(3 * b * b * 10 ** 100), 10 ** 50 * (2 * a + b))
            th = tl + Fr(1, 10 ** 50 * (2 * a + b))
            al, ah = atan_br(tl)[0], atan_br(th)[1]
        else:
            al = ah = Fr(0)
        al, ah = Fr((al.numerator * 10 ** 45) // al.denominator, 10 ** 45), Fr(-((-ah.numerator * 10 ** 45) // ah.denominator), 10 ** 45)
        n = 0
        for m in range(4800):
            x = max(ah - m * lo_pi, (m + 1) * hi_pi - al)    # greatest distance of a point of the closed cell from v
            if x <= X:
                n += 1
                if F0 + C * x < g[m]:
                    g[m], src[m] = F0 + C * x, "(%d,%d)" % (a, b)
        left.append(float(al) * 57.29577951308232)
        print("v = (%d,%d) at %.4f deg: cells within X: %d" % (a, b, left[-1], n))
    print("largest f* %s on cell %d; mean <= %s; least f* > .2044: %s, least %s" % (up(max(g)), max(range(4800), key=lambda m: g[m]), up(sum(g) / 4800), min(g) > Fr(2044, 10000), up(min(g))))
    print("f* <= .393059 on every cell:", max(g) <= Fr(393059, 10 ** 6), " mean <= .355095:", sum(g) / 4800 <= Fr(355095, 10 ** 6))
    print("cells above .3900:", [m for m in range(4800) if g[m] > Fr(39, 100)])
    print("cells changed: %d; cells above .4000 before, now by:" % sum(x != "cert" for x in src),
          {k: [m for m in range(4800) if src[m] == k and f[m] > Fr(2, 5)] for k in sorted(set(src))})
    # the count
    k2 = lambda F, c: (F - c) ** 2 * (1 + (pi_hi / 12) ** 2)
    for F, c, b_ in ((Fr(393059, 10 ** 6), Fr(2044, 10 ** 4), Fr(2044, 10 ** 4)), (Fr(3931, 10 ** 4), Fr(2044, 10 ** 4), Fr(2044, 10 ** 4)), (Fr(3931, 10 ** 4), Fr(1917, 10 ** 4), Fr(1917, 10 ** 4))):
        print("F = %s, c0 = b = %s: kappa^2 = (F - c0)^2 (1 + (pi/12)^2) < b^2: %s; kappa <= %s; F <= c0 + b: %s" % (
            up(F), up(b_, 4), k2(F, c) < b_ ** 2, up(Fr(isqrt((k2(F, c) * 10 ** 40).__ceil__()) + 1, 10 ** 20)), F <= c + b_))
    print("(1 + (pi/12)^2) < 1.0338^2:", 1 + (pi_hi / 12) ** 2 < Fr(10338, 10000) ** 2)
    json.dump([str(x) for x in g], open(sys.argv[3], "w")) if len(sys.argv) > 3 else None


if __name__ == "__main__":
    main()
