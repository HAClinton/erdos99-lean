"""Copies the two coefficient files into markdown tables and prints the exact constants of section 3 (integers and fractions; bounds rounded outward).
usage: mktable.py <R21b.txt> <A21b.txt> <out folder>        writes TABLES.md there, prints the constants"""
import hashlib
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt

PI_LO, PI_HI = Fr(3141592653589793, 10 ** 15), Fr(3141592653589794, 10 ** 15)
BIG = 10 ** 14


def rt_up(n):
    n = Fr(n)
    return Fr(isqrt(n.numerator * BIG * BIG // n.denominator + 1) + 1, BIG)


def rt_lo(n):
    n = Fr(n)
    return Fr(isqrt(n.numerator * BIG * BIG // n.denominator), BIG)


def up(x, d):
    return "%.*f" % (d, -(-x.numerator * 10 ** d // x.denominator) / 10 ** d)


def lo(x, d):
    return "%.*f" % (d, (x.numerator * 10 ** d // x.denominator) / 10 ** d)


def load(fn):
    t = open(fn).read().split()
    K, J, den, sym = map(int, t[:4])
    a = list(map(int, t[4:]))
    w = 2 + 2 * (2 + 2 * J)
    assert len(a) == K * w
    rows = []
    for i in range(K):
        r = a[i * w:(i + 1) * w]
        z = [(r[2 + 2 * j], r[3 + 2 * j]) for j in range(2 + 2 * J)]
        assert z[1] == (0, 0)
        rows.append((r[0], r[1], z[0], z[2:2 + J], z[2 + J:]))       # p, q, c, alpha_1.., beta_1..
    return K, J, den, sym, rows


def cx(z):
    a, b = z
    if a == 0 and b == 0:
        return "0"
    if b == 0:
        return "%d" % a
    if a == 0:
        return "%di" % b
    return "%d%+di" % (a, b)


def mirror(rows, sym):
    """exact: wave s(k) has c = c_k, alpha = -alpha_k, beta = beta_k; wave -k with kappa is wave k with -conj(kappa)"""
    D = {(r[0], r[1]): r for r in rows}
    assert len(D) == len(rows) and all((-p, -q) not in D for p, q in D)
    for p, q, c, al, be in rows:
        P, Q = (-p, q - p) if sym == 90 else (p, p - q)
        want = [c] + [(-a, -b) for a, b in al] + list(be)
        if (P, Q) in D:
            r = D[(P, Q)]
        else:
            r = D[(-P, -Q)]
            want = [(-a, b) for a, b in want]
        assert [r[2]] + list(r[3]) + list(r[4]) == want, (p, q)
    return True


out = []
for name, fn in (("R", sys.argv[1]), ("A", sys.argv[2])):
    K, J, den, sym, rows = load(fn)
    sha = hashlib.sha256(open(fn, "rb").read()).hexdigest()
    out.append("**Table %s** (Φ_%s; file `%s`, sha256 %s). Every entry divided by %d = 2²⁰; α_{k0} = 0.\n" % (name, name, fn.replace("\\", "/").split("/")[-1], sha, den))
    out.append("| (p, q) | c | α₁ | α₂ | α₃ | β₁ | β₂ | β₃ |\n|---|---|---|---|---|---|---|---|")
    for p, q, c, al, be in rows:
        out.append("| (%d, %d) | " % (p, q) + " | ".join(cx(z) for z in [c, *al, *be]) + " |")
    out.append("")
    px, py = sum(r[2][0] * r[0] for r in rows), sum(r[2][0] * (2 * r[1] - r[0]) for r in rows)
    m = lambda z: rt_up(z[0] ** 2 + z[1] ** 2) / den
    kn = lambda r: rt_up(Fr(4 * (r[0] ** 2 - r[0] * r[1] + r[1] ** 2), 3))
    C = sum(m(r[2]) for r in rows)
    E = sum(m(z) for r in rows for z in [*r[3], *r[4]])
    U = sum(PI_HI * kn(r) * m(r[2]) + sum(m(z) for z in [*r[3], *r[4]]) for r in rows)
    each = max(Fr(3001, 1000) * m(r[2]) + sum(m(z) for z in [*r[3], *r[4]]) for r in rows)
    g = gcd(gcd(px, py), den)
    print("%s: K = %d, J = %d, den = %d, mirror line %d deg, mirror symmetry exact: %s" % (name, K, J, den, sym, mirror(rows, sym)))
    print("  P = pi/%d (%d, %d/sqrt 3) = pi/%d (%d, %d/sqrt 3), |P| >= %s" % (den, px, py, den // g, px // g, py // g, lo(PI_LO * rt_lo(px * px + Fr(py * py, 3)) / den, 7)))
    print("  max |k|^2 = %s, largest |p|, |q| = %d, %d" % (max(Fr(4 * (r[0] ** 2 - r[0] * r[1] + r[1] ** 2), 3) for r in rows), max(abs(r[0]) for r in rows), max(abs(r[1]) for r in rows)))
    print("  c0 = sum |c_k| <= %s, a0 = sum |alpha|+|beta| <= %s, c0 + a0 pi/6 <= %s" % (up(C, 5), up(E, 5), up(C + E * PI_HI / 6, 5)))
    print("  sup |Phi| on unit edges <= %s, on all edges <= %s" % (up(U, 4), up(2 * U, 4)))
    print("  max over k of 3.001 |c_k| + sum(|alpha|+|beta|) <= %s" % up(each, 4))
# the two vectors together: cos x >= 1 - x^2/2 at 14.3 and 15.7 degrees
r = PI_HI / 180
print("x0 = 14.3 deg: .2110002 (1 - x0^2/2) >= %s; .2124023 (1 - (30 deg - x0)^2/2) >= %s" % (
    lo(Fr(2110002, 10 ** 7) * (1 - (Fr(143, 10) * r) ** 2 / 2), 6), lo(Fr(2124023, 10 ** 7) * (1 - (Fr(157, 10) * r) ** 2 / 2), 6)))
with open(sys.argv[3] + "/TABLES.md", "w", encoding="utf-8", newline="\n") as f:
    f.write("\n".join(out))
