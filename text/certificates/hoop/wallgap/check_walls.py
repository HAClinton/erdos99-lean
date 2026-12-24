"""Push WALLGAP, the exact check of the walls (hypotheses (A1) to (A5) of Lemma W in WALLGAP.md). Shares no code with the search; no float decides anything.
usage: check_walls.py walls.json cert_v6m.json [mutation]
mutation (controls that must fail): point (raised), dist0, dist1, ... (point 0, 1, ... pushed down 2^-20: fails where it had a contact below), lo, period,
overlap;  (control that must only raise the constant C) dropend

Format of walls.json: a list of {"v": [a, b], "windows": [{"k", "A", "EL", "ER": [list, ...], "lo", "hi"}]}; points are integers / 2^40 in the frame where
the site (i, j) is (i + j/2, j*sqrt3/2); lo, hi integers / 2^40.
Numbers p + q*sqrt3 with p, q rational: signs decided exactly (squares). sqrt3 and l = |v|: rational brackets of width 2^-200, always taken on the losing side.
For a window with period P = k*v: run(q, r) = EL + (A + jP, 0 <= j < q) + (ER[r] + qP), q >= 0."""
import json
import math
import sys
from fractions import Fraction as Fr

U = 1 << 40
B = 1 << 200
S3 = (Fr(math.isqrt(3 * B * B), B), Fr(math.isqrt(3 * B * B) + 1, B))


def sgn(p, q):
    """sign of p + q*sqrt3, exact (integers or Fractions)"""
    if p >= 0 and q >= 0:
        return 0 if p == 0 and q == 0 else 1
    if p <= 0 and q <= 0:
        return -1
    d = p * p - 3 * q * q
    if d == 0:
        return 0
    return (1 if d > 0 else -1) if p > 0 else (-1 if d > 0 else 1)


def close(X, Y, i, j):
    """is |(X, Y)/2^40 - (i + j/2, j sqrt3/2)| < 1 ? exact: 4*2^80*(d^2 - 1) = p + q sqrt3"""
    x = 2 * X - (2 * i + j) * U
    return sgn(x * x + 4 * Y * Y + 3 * j * j * U * U - 4 * U * U, -4 * Y * j * U) < 0


def sites(pt):
    X, Y = pt
    out = set()
    j0 = (Y * 1155) // (1000 * U)                          # Y/(sqrt3/2) = 1.1547 Y; the block of 7 x 7 round it holds every site within 1 (|j - 1.1547Y| < 1.16)
    for j in range(j0 - 3, j0 + 5):
        i0 = (2 * X - j * U) // (2 * U)
        for i in range(i0 - 2, i0 + 4):                    # |x - i - j/2| < 1
            if close(X, Y, i, j):
                out.add((i, j))
    return out


def up(x, d=7):
    return Fr(-((-x.numerator * 10 ** d) // x.denominator), 10 ** d)


def ceil6(x):
    """x rounded up to 6 decimals, as printed text"""
    return "%d.%06d" % divmod(int(up(x, 6) * 10 ** 6), 10 ** 6)


def check(entry, X):
    """X = largest |x| used in the constants (rational, radians). returns (F0 up, C up, details) or raises AssertionError"""
    a, b = entry["v"]
    assert math.gcd(a, b) == 1
    n2 = a * a + a * b + b * b
    l = (Fr(math.isqrt(n2 * B * B), B), Fr(math.isqrt(n2 * B * B) + 1, B))
    s_lo = S3[0] / 2 / l[1]
    sec = 1 / (1 - X * X / 2)                              # >= 1/cos X
    tanX = X * sec                                         # >= tan X
    assert 0 < X < Fr(1, 100)
    F0, Csum, last, det, T0 = S3[1] / 4, Fr(0), Fr(0), [], Fr(0)
    # coordinates along v and across it, times l: t = ((a + b/2) X + b sqrt3/2 Y), y = ((a + b/2) Y - b sqrt3/2 X); pairs (p, q) for p + q sqrt3, times 2U
    tc = lambda p: ((2 * a + b) * p[0], b * p[1])
    yc = lambda p: ((2 * a + b) * p[1], -b * p[0])
    val = lambda z, hi: (Fr(z[0]) + z[1] * S3[1 if (z[1] > 0) == hi else 0]) / (2 * U)      # bracket of l * coordinate
    for w in entry["windows"]:
        k, A, EL, lo, hi = w["k"], w["A"], w["EL"], Fr(w["lo"], U), Fr(w["hi"], U)
        assert k >= 1 and len(A) > 0
        # (A5) the windows: 0 <= lo < hi, one after the other, the last one ends at s - tan X or earlier
        assert last <= lo < hi and hi <= s_lo - tanX, "window order"
        last = hi
        pa, pb = k * a, k * b
        kl = (k * l[0], k * l[1])

        def far(P1, P2, j):
            """|P2 + jP - P1| >= 1, exact"""
            dx = 2 * (P2[0] - P1[0]) + j * (2 * pa + pb) * U
            dy = P2[1] - P1[1]
            return sgn(dx * dx + 4 * dy * dy + 3 * (j * pb * U) ** 2 - 4 * U * U, 4 * dy * j * pb * U) >= 0

        def reach(Z1, Z2):
            """every j with |j| > reach keeps |P2 + jP - P1| >= 1: k l |j| >= 1 + the largest |P2 - P1|"""
            m = max(abs(p[c]) for p in Z1 + Z2 for c in (0, 1))
            return int((1 + Fr(3 * m, U)) / kl[0]) + 1      # |P2 - P1| <= 2 sqrt2 m < 3 m

        opts = []
        for ER in w["ER"]:
            # (A1) all distances in run(q), every q >= 0
            J = max(reach(A, A), reach(EL, A) if EL else 0, reach(EL, ER) if EL and ER else 0, reach(A, ER) if ER else 0)
            for c in range(len(A)):
                for d in range(len(A)):
                    for j in range(0 if d > c else 1, J + 1):
                        assert far(A[c], A[d], j), "distance A A"
                for p in EL:
                    for j in range(0, J + 1):
                        assert far(p, A[c], j), "distance EL A"
                for p in ER:
                    for j in range(1, J + 1):
                        assert far(A[c], p, j), "distance A ER"
            for p in EL:
                for r in ER:
                    for j in range(0, J + 1):
                        assert far(p, r, j), "distance EL ER"
            for Z in (EL, ER):
                for c in range(len(Z)):
                    for d in range(c):
                        assert far(Z[c], Z[d], 0), "distance in an end"
            # (A2) heights: every point at most lo above the anchor line
            for p in A + EL + ER:
                assert val(yc(p), True) <= lo * l[0], "height"
            # (A3) sites knocked out, on the lines at or below the anchor line (a*j - b*i <= 0), and the count for every q
            low = lambda Z: {e for p in Z for e in sites(p) if a * e[1] - b * e[0] <= 0}
            NL, NA, NR = low(EL), low(A), low(ER)
            shift = lambda Z, j: {(e[0] + j * pa, e[1] + j * pb) for e in Z}
            # index of a site in its class mod P: spread of the classes, for the range of q to test
            idx = {}
            for e in NL | NA | NR:
                t = (e[0] // pa) if pa else e[1] // pb
                idx.setdefault((e[0] - t * pa, e[1] - t * pb), []).append(t)
            spread = max(max(z) - min(z) for z in idx.values())
            gains, mid = [], set()
            for q in range(0, spread + 4):
                gains.append(len(EL) + q * len(A) + len(ER) - len(NL | mid | shift(NR, q)))
                mid |= shift(NA, q)
            G, e = gains[-1] - gains[-2], gains[0]
            assert all(g == e + q * G for q, g in enumerate(gains)), "count not linear %s" % gains
            assert G >= 1, "no gain"
            # (A4) extent along v
            xs = lambda Z, hi: [val(tc(p), hi) for p in Z]
            xlo = min(xs(EL + A + ER, False)) / l[0] if min(xs(EL + A + ER, False)) < 0 else min(xs(EL + A + ER, False)) / l[1]
            cand = xs(EL + ER, True) + [z - k * n2 for z in xs(A, True)]
            xhi = max(cand) / (l[0] if max(cand) > 0 else l[1])
            ys = [val(yc(p), True) for p in A + EL + ER], [val(yc(p), False) for p in A + EL + ER]
            D = (max(ys[0]) - min(ys[1])) / l[0]
            T0 = max(T0, hi - min(ys[1]) / l[0] + Fr(101, 100))   # a site knocked out is less than 1 deeper than an added point; .01 for the tilt
            wd = xhi - xlo
            assert wd >= 0
            opts.append((wd, e, D))
            assert len(opts) == 1 or G == Gk
            Gk = G
        D = max(o[2] for o in opts)
        # sup over the free length L >= max wd of G L/(k l) - (best run that fits): reached just below a length wd_r + q k l
        big = max(o[0] for o in opts)
        need = big + kl[1] + 1 + D * X + l[1]                        # shortest usable terrace
        assert (hi - lo) / tanX >= need * sec, "window too short"
        worst = None
        for wd, e, _ in opts:
            q = int((big + kl[1] - wd) / kl[0]) + 2
            L = (wd + q * kl[0], wd + q * kl[1])
            best = None
            for w2, e2, _ in opts:
                # number of periods that surely fits strictly below the length L: w2 + q2 k l <= L, q2 the largest with room left (own breakpoint: q - 1)
                q2 = q - 1 if (w2, e2) == (wd, e) else math.floor((L[0] - w2) / kl[1])
                if (w2, e2) != (wd, e) and w2 + q2 * kl[1] > L[0] - Fr(1, 10 ** 12):
                    q2 -= 1
                if best is None or q2 * Gk + e2 > best:
                    best = q2 * Gk + e2
            loss = Gk * L[1] / kl[0] - best
            worst = loss if worst is None or loss > worst else worst
        c = Gk * (1 + D * X) * sec / kl[0] + Fr(Gk, k) + worst
        F0 -= Fr(Gk, k) * (hi - lo)
        Csum += c
        det.append((k, Gk, float(lo), float(hi), len(A), len(EL), len(opts), float(c)))
    return up(F0), up(l[1] * Csum, 4), det, up(T0, 3)


def main():
    W = json.load(open(sys.argv[1]))
    J = json.load(open(sys.argv[2]))
    mut = sys.argv[3] if len(sys.argv) > 3 else ""
    if mut:
        w = W[0]["windows"][0]
        if mut == "point":
            w["A"][0][0] += 1 << 12
            w["A"][0][1] += 1 << 12
        if mut.startswith("dist"):                          # one point of A pushed 2^-20 straight down from the wall: its height stays legal
            p = w["A"][int(mut[4:] or 0)]                   # (first family is v = (1, 0): down is -y)
            assert W[0]["v"] == [1, 0]
            p[1] -= 1 << 20
        if mut == "lo":
            w["lo"] -= 1 << 14
        if mut == "period":
            w["k"] += 1
        if mut == "overlap":
            W[0]["windows"][1]["lo"] = w["hi"] - 1
        if mut == "dropend":
            w["EL"] = w["EL"][:-1]
    s = [0] * 4800
    for c in J["cells"]:
        s[c["m0"]] = sum((len(J["templates"][t]["A"]) - len(J["templates"][t]["R"])) * (hi - lo) for t, lo, hi in c["w"])
    assert sum(s) == 408231962113775                         # the certificate of E77REV:OWN
    f = [S3[1] / 4 - Fr(z, U) for z in s]
    PI = (Fr(314159265358979, 10 ** 14), Fr(314159265358980, 10 ** 14))
    cell = PI[1] / 28800
    new = list(f)
    # COUNTR:WALL30 (CONFIRMED) on the last six cells
    for m in range(4794, 4800):
        new[m] = min(new[m], Fr(3640, 10000))
    for e in W:
        a, b = e["v"]
        X = Fr(e["X"], 10 ** 6)
        F0, C, det, T0 = check(e, X)
        # the angle of v: bracket of phi/cell from sin^2 phi = 3 b^2/(4 n2), by a decimal guess checked with Taylor bounds of sin
        n2 = a * a + a * b + b * b
        guess = Fr(round(math.atan2(b * math.sqrt(3), 2 * a + b) * 10 ** 13), 10 ** 13)

        def sinb(x):                                         # bracket of sin x, 0 <= x < 1
            t, z, u = x, x, 1
            while u < 25:
                t = -t * x * x / ((u + 1) * (u + 2))
                u += 2
                z += t
            return z - abs(t), z + abs(t)
        d = Fr(1, 10 ** 12)
        phi = (max(guess - d, Fr(0)), guess + d)
        assert (b == 0 or sinb(phi[0])[1] ** 2 * 4 * n2 <= 3 * b * b) and 3 * b * b <= sinb(phi[1])[0] ** 2 * 4 * n2
        print("v = (%d,%d): mean cost at tilt x from v: <= %s + %s*sin|x| (0 < |x| <= %s), equal to the lattice from depth %.3f on" % (a, b, ceil6(F0), ceil6(C), ceil6(X), float(T0)))
        for z in det:
            print("   k %d gain %d depth %.6f to %.6f |A| %d |EL| %d right ends %d, loss per run %.3f" % z)
        for m in range(4800):
            x = max(abs(m * cell - phi[0]), abs((m + 1) * cell - phi[0])) + Fr(1, 10 ** 10)
            if x <= X:
                new[m] = min(new[m], F0 + C * x)
    print("cells after all walls (f = the certificate, with COUNTR:WALL30 on the last six):")
    for F in ("0.3900", "0.3950", "0.4000", "0.4021", "0.4043", "0.4084"):
        bad = [m for m in range(4800) if new[m] > Fr(F)]
        print("  cost bound > %s: %d cells %s" % (F, len(bad), bad if len(bad) < 40 else ""))
    M = max(range(4800), key=lambda m: new[m])
    print("largest cost bound %s on cell %d; mean over all tilts <= %s (before %s); all rounded up" % (ceil6(new[M]), M, ceil6(sum(new) / 4800), ceil6(sum(f) / 4800)))
    old = [m for m in range(4800) if f[m] > Fr(4, 10)]
    print("every cell with a new bound (cell: before -> now), rounded up:")
    ch = [m for m in range(4800) if new[m] < f[m]]
    for r in range(0, len(ch), 6):
        print("   " + "; ".join("%d: %.5f -> %.5f" % (m, float(up(f[m], 5)), float(up(new[m], 5))) for m in ch[r:r + 6]))
    print("stretches with f > .4000 before, largest bound now:")
    k = 0
    while k < len(old):
        e = k
        while e + 1 < len(old) and old[e + 1] == old[e] + 1:
            e += 1
        seg = range(old[k], old[e] + 1)
        print("  cells %d-%d: %s -> %s" % (old[k], old[e], ceil6(max(f[m] for m in seg)), ceil6(max(new[m] for m in seg))))
        k = e + 1
    print("ALL CHECKS PASS" if max(new) <= Fr(4, 10) else "WALLS VALID, BUT SOME CELLS ARE ABOVE .4000")


if __name__ == "__main__":
    main()
