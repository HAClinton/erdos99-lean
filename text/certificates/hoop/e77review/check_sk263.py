"""sk263's own third check of a certificate (format: HELPERS_COMMON.md), written without using b_ver's code or enclosures.
usage: check_sk263.py CERT.json part parts [mutation]
mutation (controls that must fail): point, longer_hi, longer_lo, dropsite, dup

Method. Cell [m0,m1] in units D = pi/28800, midpoint q, half-width d. For v = (x,y), with n = (sin q, cos q), t = (cos q, -sin q):
<v,n(q+s)> = <v,n>cos s + <v,t>sin s, so for |s| <= d the value lies in [P - |P|d^2/2 - |B|d, P + |P|d^2/2 + |B|d], P = <v,n>, B = <v,t>.
P, B are integers at 2^-100 from integers (points 2^-40, constants 2^-60, constants correct to 2^-59); with |x|,|y|,|i|,|j| < 200 every error is < 2^-49;
SLACK = 2^-45 is charged against us in every test. sin, cos: Taylor series in decimal, 60 digits, pi to 50 digits.
Sites within distance 1 of a point: float search over the 3x3 block round the nearest row and column (|j - y/h| < 1.155, |i - (x - j/2)| < 1), kept
when the float distance^2 is < 1 + 1e-10 (float error < 1e-12): a superset, which is enough for (W1), (W2). (T) is exact in integers.
"""
import sys, json
from decimal import Decimal as De, getcontext
import numpy as np

getcontext().prec = 60
PI = De("3.14159265358979323846264338327950288419716939937510")
H = De(3).sqrt() / 2
hf = float(H)
S60 = De(2) ** 60
SLACK = 1 << 55                       # 2^-45 in units 2^-100


def sincos(x):
    s, c, t, n = De(0), De(0), De(1), 0
    while abs(t) > De(10) ** -55:
        if n % 2 == 0:
            c += t if n % 4 == 0 else -t
        else:
            s += t if n % 4 == 1 else -t
        n += 1
        t = t * x / n
    return s, c


def near(P, tol=1e-10):
    """superset of the sites at distance < 1 from the rows of the float array P"""
    j0, out = np.rint(P[:, 1] / hf), set()
    for dj in (-1, 0, 1):
        j = j0 + dj
        i0 = np.rint(P[:, 0] - j / 2)
        for di in (-1, 0, 1):
            i = i0 + di
            ok = (P[:, 0] - i - j / 2) ** 2 + (P[:, 1] - j * hf) ** 2 < 1 + tol
            out.update(zip(i[ok].astype(int).tolist(), j[ok].astype(int).tolist()))
    return out


def main():
    d = json.load(open(sys.argv[1], encoding="utf-8"))
    part, parts = int(sys.argv[2]), int(sys.argv[3])
    mut = sys.argv[4] if len(sys.argv) > 4 else ""
    assert d["unit"] == 40
    T, cells = d["templates"], d["cells"]
    iv = sorted((c["m0"], c["m1"]) for c in cells)
    assert iv[0][0] >= 0 and iv[-1][1] <= 4800 and all(a < b for a, b in iv) and all(iv[k][1] <= iv[k + 1][0] for k in range(len(iv) - 1))
    S = G = W = Gc = 0
    r2 = topw = 0
    fails = {"T": 0, "W1": 0, "W2": 0}
    npair = 0
    first = ""
    for cn, c in enumerate(cells):
        if cn % parts != part:
            continue
        m0, m1, w = c["m0"], c["m1"], [list(e) for e in c["w"]]
        if mut == "dup" and w:
            w.append(list(w[0]))
        mid, half = PI * (m0 + m1) / 57600, PI * (m1 - m0) / 57600
        s, co = sincos(mid)
        sn, cn_, hs, hc = (int((v * S60).to_integral_value()) for v in (s, co, H * s, H * co))
        dd = int(half * S60) + 2                      # half-width, up, 2^-60
        d2 = int(half * half / 2 * S60) + 2

        def rng(P, B):                                # P, B at 2^-100 -> enclosure at 2^-100
            e = ((abs(P) * d2) >> 60) + ((abs(B) * dd) >> 60) + 2 + SLACK
            return P - e, P + e

        def site(i, j):
            k = 2 * i + j
            return rng((k * sn + 2 * j * hc) << 39, (k * cn_ - 2 * j * hs) << 39)

        ent = []
        for t, lo, hi in w:
            Z, A = [tuple(z) for z in T[t]["R"]], [tuple(a) for a in T[t]["A"]]
            if mut == "point":
                A[0] = (A[0][0], A[0][1] + (1 << 34))
            if mut == "dropsite" and Z:
                Z = Z[:-1]
            if mut == "longer_hi":
                hi += 1 << 28
            if mut == "longer_lo":
                lo -= 1 << 28
            assert len(set(Z)) == len(Z)
            g = len(A) - len(Z)
            bad = g < 1
            for a in range(len(A)):
                r2 = max(r2, A[a][0] ** 2 + A[a][1] ** 2)
                for b in range(a):
                    if (A[a][0] - A[b][0]) ** 2 + (A[a][1] - A[b][1]) ** 2 < 1 << 80:
                        bad = True
            fails["T"] += bad
            Af = np.array(A, float) / 2.0 ** 40
            lo100, hi100 = lo << 60, hi << 60
            bad = not (0 <= lo < hi)
            for x, y in A:
                if rng(x * sn + y * cn_, x * cn_ - y * sn)[1] > lo100:
                    bad = True
            for e in near(Af) - set(Z):
                if site(*e)[0] < hi100:
                    bad = True
            fails["W1"] += bad
            topw = max(topw, hi)
            ent.append((Af, lo100, hi100))
            S += (m1 - m0) * g * (hi - lo)
            G += (m1 - m0) * g
            W += g * (hi - lo)
            Gc += g
        for p, (A1, lo1, hi1) in enumerate(ent):
            for q, (A2, lo2, hi2) in enumerate(ent):
                D = (A1[:, None, :] - A2[None, :, :]).reshape(-1, 2)
                for cc in near(D):
                    if p == q and cc == (0, 0):
                        continue
                    npair += 1
                    a, b = site(*cc)
                    if not (hi1 - a <= lo2 or lo1 - b >= hi2):
                        fails["W2"] += 1
                        first = first or f"cell {m0} entries {p},{q} c {cc}"
    print(json.dumps({"part": part, "parts": parts, "mut": mut, "fails": fails, "first": first, "conflict_vectors": npair, "S": S, "G": G, "W": W, "Gc": Gc,
                      "r2_units_2^-80": r2, "top_window": topw}))


if __name__ == "__main__":
    main()
