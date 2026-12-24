"""h5: the numbers of section 4.5 from a certificate in wide cells, exact (Fractions; every rounding on the losing side; no float decides anything).
It takes the validity of the lists (conditions (T), (W1), (W2)) and of the seven families ((A1) to (A5), F0, C0) from the other programs and computes
  f(cell) = the least of  sqrt3/4 - sum g (hi - lo),  F0 + C0 x over the families with x <= X (x = the greatest distance of a point of the closed cell from v's direction),
            .3870 on the last six cells (Lemma 4.6; its arithmetic is checked here too),
the largest value F1, the mean, eta = mean (f - F)^+ and eta2 = mean (f - F2)^+, F = .3540, and the inequalities of Lemma 4.9:
  (i)   (F1 - F)^2 < q^2 (1 - l1^2/4)
  (ii)  q l > (F2 - F) l/sqrt(1 - l^2/4) + 2 pi eta2 at l = l1 and l = l2, where l2 >= 2 pi eta/q
  (iii) l2 < h(pi) = pi/sqrt(1 + pi^2/4)
with q = b - 1.0338 (F - c0), b = c0 = .2044, and 1 + (pi/12)^2 < 1.0338^2.
usage: final_numbers.py small.json F2 l1 [old]     (old: also the numbers with every list of the file, for the comparison with the 4800-cell certificate)"""
import json
import sys
from fractions import Fraction as Q
from math import isqrt

N = 10 ** 40
S3 = Q(isqrt(3 * N * N) + 1, N)
S3L = Q(isqrt(3 * N * N), N)


def atan_inv(n):
    s, k = Q(0), 0
    while Q(1, (2 * k + 1) * n ** (2 * k + 1)) > Q(1, 10 ** 45):
        s += Q((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
        k += 1
    e = Q(1, (2 * k + 1) * n ** (2 * k + 1))
    return s - e, s + e


a5, a239 = atan_inv(5), atan_inv(239)
rd = lambda x: Q(x.numerator * N // x.denominator, N)
PL, PH = rd(16 * a5[0] - 4 * a239[1]), rd(16 * a5[1] - 4 * a239[0]) + Q(1, N)
assert Q(31415926535, 10 ** 10) < PL < PH < PL + Q(1, 10 ** 35)


def rt(x, up):
    r = isqrt(x.numerator * N * N // x.denominator)
    return Q(r + 1, N) if up else Q(r, N)


def dec(x, d, up=True):
    n = x.numerator * 10 ** d
    q = -((-n) // x.denominator) if up else n // x.denominator
    return "%s%d.%0*d" % ("-" if q < 0 else "", abs(q) // 10 ** d, d, abs(q) % 10 ** d)


def atan(x):
    """bracket of atan x, 0 <= x <= 1/sqrt3 + 1e-9"""
    s, p, k = Q(0), x, 0
    while p > Q(1, 10 ** 30):
        s += (-1) ** k * p / (2 * k + 1)
        p = rd(p * x * x) + Q(1, N)                        # rounded up: each term off by < 1e-38
        k += 1
    return s - p - Q(1, 10 ** 30), s + p + Q(1, 10 ** 30)


# v, X in 1e-6, F0, C0 (both rounded up by check_walls.py and by sk280_exact.py, same digits)
FAM = [((1, 0), 1800, "0.359776", "6.9990"), ((4, 1), 230, "0.351401", "34.3601"), ((3, 1), 740, "0.367174", "18.6107"), ((5, 2), 200, "0.362901", "24.8581"),
       ((2, 1), 1760, "0.370440", "12.6553"), ((3, 2), 460, "0.368316", "33.1403"), ((4, 3), 400, "0.378326", "26.6976")]


def main():
    J = json.load(open(sys.argv[1], encoding="utf-8"))
    F2, l1 = Q(sys.argv[2]), Q(sys.argv[3])
    F, b, c0 = Q("0.3540"), Q("0.2044"), Q("0.2044")
    assert J["unit"] == 40
    g = [len(t["A"]) - len(t["R"]) for t in J["templates"]]
    s = [None] * 4800
    for c in J["cells"]:
        z = sum(g[t] * (hi - lo) for t, lo, hi in c["w"])
        for m in range(c["m0"], c["m1"]):
            assert s[m] is None
            s[m] = z
    print("cells with a list: %d of 4800 tilt cells, %d lists, %d windows, %d templates, %d points put in, %d sites taken out" % (
        sum(x is not None for x in s), len(J["cells"]), sum(len(c["w"]) for c in J["cells"]), len(g), sum(len(t["A"]) for t in J["templates"]), sum(len(t["R"]) for t in J["templates"])))
    f = [S3 / 4 - Q(x or 0, 2 ** 40) for x in s]
    raw = list(f)
    # Lemma 4.6
    X = Q(375, 10 ** 4) * PH / 180
    h_up, h_lo = S3 / 2, S3L / 2
    cost = S3 / 4 - (h_lo * (2 - S3) * (2 * (1 - X * X / 2) - S3) - 27 * h_up * X)
    print("Lemma 4.6: cost <= %s; below .3870: %s" % (dec(cost, 6), cost < Q("0.3870")))
    assert cost < Q("0.3870") and (1 - h_up) / (X / (1 - X * X / 2)) > 200
    src = ["list"] * 4800
    for m in range(4794, 4800):
        if Q("0.3870") < f[m]:
            f[m], src[m] = Q("0.3870"), "30"
    for (a, bb), Xf, F0, C in FAM:
        Xf, F0, C, n = Q(Xf, 10 ** 6), Q(F0), Q(C), 0
        lo, hi = (atan(S3L * bb / (2 * a + bb))[0], atan(S3 * bb / (2 * a + bb))[1]) if bb else (Q(0), Q(0))
        for m in range(4800):
            x = max(hi - m * PL / 28800, (m + 1) * PH / 28800 - lo)
            if x <= Xf:
                n += 1
                if F0 + C * x < f[m]:
                    f[m], src[m] = F0 + C * x, "%d,%d" % (a, bb)
        print("family (%d,%d): %d cells within X, used on %d" % (a, bb, n, src.count("%d,%d" % (a, bb))))
    F1, mean = max(f), sum(f) / 4800
    eta, eta2 = sum(max(x - F, 0) for x in f) / 4800, sum(max(x - F2, 0) for x in f) / 4800
    print("without the families and Lemma 4.6: largest %s, cells above .4037: %d" % (dec(max(raw), 6), sum(x > Q("0.4037") for x in raw)))
    print("F1 = %s on cell %d, least f %s, mean f <= %s, mean (f - .3540)^+ <= %s, mean (f - %s)^+ <= %s" % (
        dec(F1, 6), f.index(F1), dec(min(f), 4, False), dec(mean, 6), dec(eta, 7), sys.argv[2], dec(eta2, 7)))
    F1 = max(F1, Q("0.393059"))
    assert F1 == Q("0.393059") and 1 + (PH / 12) ** 2 < Q("1.0338") ** 2
    q = b - Q("1.0338") * (F - c0)
    lam = 2 * PH * eta / q
    l2 = Q(-((-lam.numerator * 10 ** 4) // lam.denominator), 10 ** 4)
    hpi = PL / rt(1 + PH * PH / 4, True)
    print("q = b - 1.0338 (F - c0) = %s; 2 pi eta/q <= l2 = %s; h(pi) >= %s" % (dec(q, 7, False), dec(l2, 4), dec(hpi, 4, False)))
    i1 = (F1 - F) ** 2 < q * q * (1 - l1 * l1 / 4)
    m = lambda l: l / rt(1 - l * l / 4, False)
    ok = [q * l - (F2 - F) * m(l) - 2 * PH * eta2 for l in (l1, l2)]
    print("(i) at l1 = %s: %s   (ii) slack at l1 >= %s, at l2 >= %s   (iii) l2 < h(pi): %s" % (sys.argv[3], i1, dec(ok[0], 5, False), dec(ok[1], 5, False), l2 < hpi))
    print("CLOSES (Lemma 4.9):", i1 and min(ok) > 0 and l2 < hpi)
    r = (F1 - F) / q
    low = 2 * rt(1 - r * r, False)
    print("the two inequalities alone: %s < %s: %s" % (dec(lam, 4), dec(low, 4, False), lam < low))


if __name__ == "__main__":
    main()
