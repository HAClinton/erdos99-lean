"""Exact verifier for window certificates (cert_*.json, format in ../HELPERS_COMMON.md). Referee sk263, helper b_ver.

  python -X utf8 -B verify.py CERT.json [--part i n] [--jobs J] [--json OUT.json] [--max-show 10]

--part i n (i = 0..n-1) tests (T), (W1), (W2) for cells i, i+n, i+2n, ... only; the format checks, the disjointness of the cells and
all sums always cover the whole file. A certificate is verified when every part exits 0. Exit code: 0 no failed check, 1 failed
checks, 2 the file is outside the format or the size limits (nothing was decided).

ARITHMETIC. Python integers and numpy int64 only; no float is used anywhere. Unit u = 2^-40. Added points and window ends are integers
in u. Site (i,j) = (k/2, j h) with k = 2i + j, h = sqrt(3)/2. Limits enforced on input: |X|, |Y|, LO, HI <= 2^46 (that is 64).

PROOFS OF THE STEPS

(1) Distance to a site, exact. For d = (X,Y) in u and c = (i,j), put dx = X - k 2^39. Then
    2^80 |d - c|^2 = dx^2 + (Y - j sqrt3 2^39)^2 = dx^2 + Y^2 + 3 j^2 2^78 - sqrt3 (Y j 2^40).
    So |d - c| < 1 iff P < Q sqrt3 with integers P = dx^2 + Y^2 + 3 j^2 2^78 - 2^80, Q = Y j 2^40. For Q >= 0 that is: P < 0 or
    P^2 < 3 Q^2; for Q < 0: P < 0 and P^2 > 3 Q^2. (`near_exact`)

(2) Search box: no site is missed. Let |d - c| < 1, |Y| <= 2^47. Vertically |Y/(2^40 h) - j| < 1/h < 1.155. With t = Y/(2^40 h) and F the
    computed ((Y >> 20) * 1210791) >> 40: 1210791 <= 2^20/h < 1210792, so (Y>>20)*1210791/2^40 differs from t by at most
    (2/sqrt3) 2^-20 + 2^27 2^-40 < 2^-12; hence t - 1.001 < F < t + 0.001, and j lies in (F - 1.156, F + 2.156), i.e. F-1 <= j <= F+2.
    The code tests F-2 .. F+3. Horizontally s = X/2^40 - j/2 satisfies |s - i| < 1, so i is floor(s) or floor(s)+1; floor(s) is
    computed exactly as (X - j 2^39) >> 40. (`near_sites`; both E(T), with d in A, and K(T1,T2), with d in A1 - A2, use it.)

(3) int64 prefilter of (1), candidates of (2). |dx| <= 2^40; |Y/2^40 - j h| <= 4h < 3.47 (from |t - j| < 4), so |dy| < 2^42.
    With s39 = floor(sqrt3 2^39), y0 = Y - j s39 differs from dy by at most |j| <= 170 < 2^8. Let x1 = dx >> 12, y1 = y0 >> 12:
    dx/2^12 = x1 + e, dy/2^12 = y1 + e', |e| < 1, |e'| < 1 + 2^-4. |x1| <= 2^28, |y1| <= 2^30, so x1^2 + y1^2 < 2^61 (no overflow),
    and it differs from (dx^2 + dy^2)/2^24 by less than 2*2^28 + 1 + 2.2*2^30 + 2 < 2^32. So a value < 2^56 - 2^32 proves |d-c| < 1, a value
    > 2^56 + 2^32 proves |d-c| > 1, and only the rest go to (1).

(4) Two added points: X, Y differences are integers, the test dX^2 + dY^2 >= 2^80 is done in Python integers.

(5) Trigonometric constants (`trig`). pi by Machin's formula in integers at 2^-200: every floor costs < 1 unit, < 100 terms per series, alternating
    tail < 1 unit, so the error is < 16*101 + 4*101 < 2^12 units. x = m pi/28800 <= pi/6 is then known to 2^12 units (m/28800 < 1, plus
    a floor). Taylor terms t' = t x^2/(n(n+1)): an error of e units of t gives <= e*0.28/2 + 3 units of t', so < 4 always; at most 60 terms
    are used, until the integer term is 0; the alternating tail is below the first left-out term, < 4 units. sin and cos are 1-Lipschitz. The total
    is < 2^12 + 1 + 244 < 2^13 units; the code widens by 2^14 and rounds outward to 2^-110. h is enclosed by integer square roots. At m = 0 and
    m = 4800 the exact values sin = 0, 1/2, cos 0 = 1, h cos 30 = 3/4 replace the enclosures (so exactly tight data can pass).

(6) Range of f(phi) = <v, n(phi)> = |v| cos(phi - theta) on a cell [p0, p1], p1 - p0 <= pi/6, any width. f' = -|v| sin(phi - theta) = x cos phi - y sin phi.
    If f'(p0) <= 0 then p0 - theta is in [0, pi] mod 2 pi, so the next maximum point of f after p0 is at distance >= pi (or is p0); if f'(p1) >= 0
    the last one before p1 is at distance >= pi (or is p1). In both cases f has no maximum point inside the cell and max f = max(f(p0), f(p1)). If neither is
    proved, the code uses the bound |v| >= max f (rounded up), always valid and equal to the maximum when there is an interior maximum. The minimum is the same with -f. End values are
    enclosed with sign-correct ends of (5). (`range_big` in Python integers at 2^-150.)

(7) The same for sites in int64 (`Cell.sites`), unit 2^-52: f = k (sin/2) + j (h cos), f' = k (cos/2) - j (h sin). Each constant is floor(c 2^52) + [0, w], w = 0 if
    exact, else 1 (2 if its enclosure straddles a grid point). K and E only hold sites with |c| <= 2 * 64 sqrt2 + 1 < 183, so |k| <= 2|c| <= 366 and |j| <= |c|/h <= 212
    (the code checks both). The constants are at most sin/2 <= 1/4, h cos <= 1, cos/2 <= 1/2, h sin <= 1/2, so every sum is < (366/2 + 212) 2^52 + 2^11 < 2^61. |c| = sqrt(i^2 + ij + j^2) is rounded up at 2^-52. Window ends enter as LO 2^12, |LO1 - HI2| 2^12 <= 2^59.
    A test passed in int64 is passed. A test not passed is repeated with (6) at 2^-150, and only that counts as failed.

(8) (W2) is tested on unordered pairs of entries. The condition for (w1, w2, c) is: hi1 - <c,n> <= lo2 on the cell, or lo1 - <c,n> >= hi2 on the cell. For (w2, w1, -c)
    it is: hi2 + <c,n> <= lo1, or lo2 + <c,n> >= hi1: the same two inequalities. And K(T2,T1) = -K(T1,T2). So each ordered pair is covered.

(9) S = sum (m1-m0) sum g (HI-LO) is an integer over 2^40, beta_T = 4 sqrt3 S/28800 = sqrt3 S/7200; its digits are floor(sqrt(3 S^2 10^(2k)))/(7200 2^40) floored.
"""
import sys, json, argparse, hashlib
from math import isqrt
import numpy as np

U = 40
ONE = 1 << U
LIM = 1 << 46
S39 = isqrt(3 << 78)            # floor(sqrt3 * 2^39)
PB = 110                        # bits of the big trig constants
SH = 52                         # bits of the int64 site constants
MTOP = 4800


class BadFile(Exception):
    pass


# ---------- (5) trigonometric constants ----------
_P = 200


def _atan_inv(q):
    t = (1 << _P) // q
    s, n, sg = 0, 1, 1
    while t:
        s += sg * (t // n)
        t //= q * q
        n += 2
        sg = -sg
    return s


_PI = 16 * _atan_inv(5) - 4 * _atan_inv(239)


def _sincos(m):
    x = m * _PI // 28800
    x2 = (x * x) >> _P
    out = []
    for t, n in ((x, 2), (1 << _P, 1)):
        s, sg = 0, 1
        while t:
            s += sg * t
            t = ((t * x2) >> _P) // (n * (n + 1))
            n += 2
            sg = -sg
        e, k = 1 << 14, _P - PB
        out.append(((s - e) >> k, -((-(s + e)) >> k)))
    return out


_HL = isqrt(3 << (2 * PB - 2))          # floor(h 2^PB)
_H = (_HL, _HL + 1)
_trig = {}


def _mulpos(a, b):                       # product of enclosures of non-negative numbers
    return ((max(a[0], 0) * b[0]) >> PB, -((-(a[1] * b[1])) >> PB))


def trig(m):
    """dict of enclosures (lo, hi) at 2^-PB: s = sin, c = cos, hs = h sin, hc = h cos at tilt m*pi/28800."""
    r = _trig.get(m)
    if r is None:
        assert 0 <= m <= MTOP
        o = 1 << PB
        if m == 0:
            r = dict(s=(0, 0), c=(o, o), hs=(0, 0), hc=_H)
        elif m == MTOP:
            hh = (_HL >> 1, (_HL >> 1) + 1)     # h/2 (floor/2 <= h/2 < floor/2 + 1)
            r = dict(s=(o // 2, o // 2), c=_H, hs=hh, hc=(3 * o // 4, 3 * o // 4))
        else:
            s, c = _sincos(m)
            r = dict(s=s, c=c, hs=_mulpos(s, _H), hc=_mulpos(c, _H))
        _trig[m] = r
    return r


# ---------- (6) range over a cell, big integers ----------
def _lin(a, A, b, B):                    # enclosure of a*alpha + b*beta, alpha in A, beta in B
    return (a * (A[0] if a >= 0 else A[1]) + b * (B[0] if b >= 0 else B[1]),
            a * (A[1] if a >= 0 else A[0]) + b * (B[1] if b >= 0 else B[0]))


def _range(f0, f1, d0, d1, norm):
    hi = max(f0[1], f1[1]) if (d0[1] <= 0 or d1[0] >= 0) else norm
    lo = min(f0[0], f1[0]) if (d0[0] >= 0 or d1[1] <= 0) else -norm
    return lo, hi


def csqrt(n):                            # ceiling of the square root
    r = isqrt(n)
    return r if r * r == n else r + 1


def range_pt(X, Y, m0, m1):
    """range of <(X,Y)u, n> over the cell in units 2^-(40+PB)."""
    a, b = trig(m0), trig(m1)
    return _range(_lin(X, a['s'], Y, a['c']), _lin(X, b['s'], Y, b['c']),
                  _lin(X, a['c'], -Y, a['s']), _lin(X, b['c'], -Y, b['s']), csqrt((X * X + Y * Y) << (2 * PB)))


def range_site(i, j, m0, m1):
    """the same for a site, units 2^-(40+PB)."""
    k = (2 * i + j) << (U - 1)           # k/2 in u
    J = j << U
    a, b = trig(m0), trig(m1)
    return _range(_lin(k, a['s'], J, a['hc']), _lin(k, b['s'], J, b['hc']),
                  _lin(k, a['c'], -J, a['hs']), _lin(k, b['c'], -J, b['hs']), csqrt((i * i + i * j + j * j) << (2 * (U + PB))))


# ---------- (7) the same for site arrays in int64 ----------
_norm = []


def norm_table():
    """ceil(sqrt(n) 2^52) for n < 40000 (|c|^2 <= 183^2 = 33489)."""
    if not _norm:
        _norm.append(np.array([csqrt(n << (2 * SH)) for n in range(40000)], dtype=np.int64))
    return _norm[0]


def _c64(enc, halve):                    # enclosure at 2^-PB -> (floor at 2^-SH, width 0/1) of value (or value/2)
    k = PB - SH + (1 if halve else 0)
    lo = enc[0] >> k
    if enc[0] == enc[1] and (lo << k) == enc[0]:
        return lo, 0
    if enc[1] > ((lo + 1) << k):         # enclosure straddles a grid point: fall back to width 2
        return lo, 2
    return lo, 1


class Cell:
    def __init__(self, m0, m1):
        self.m0, self.m1 = m0, m1
        self.k = []
        for m in (m0, m1):
            t = trig(m)
            self.k.append((_c64(t['s'], True), _c64(t['hc'], False), _c64(t['c'], True), _c64(t['hs'], False)))

    def sites(self, I, J):
        """lower bound of the minimum and upper bound of the maximum of <c, n> over the cell, unit 2^-52."""
        K = 2 * I + J
        if K.size and (np.abs(K).max() > 366 or np.abs(J).max() > 212):
            raise BadFile('site out of the proved range')
        Kp, Kn, Jp, Jn = np.maximum(K, 0), np.minimum(K, 0), np.maximum(J, 0), np.minimum(J, 0)
        f, d = [], []
        for (s, ws), (hc, whc), (c, wc), (hs, whs) in self.k:
            b = K * s + J * hc
            f.append((b + Kn * ws + Jn * whc, b + Kp * ws + Jp * whc))
            b = K * c - J * hs
            d.append((b + Kn * wc - Jp * whs, b + Kp * wc - Jn * whs))
        N = I * I + I * J + J * J
        nrm = norm_table()[N]             # an index >= 40000 would raise, never wrap
        noMax = (d[0][1] <= 0) | (d[1][0] >= 0)
        noMin = (d[0][0] >= 0) | (d[1][1] <= 0)
        return (np.where(noMin, np.minimum(f[0][0], f[1][0]), -nrm),
                np.where(noMax, np.maximum(f[0][1], f[1][1]), nrm))


# ---------- (1)-(3) sites near a vector ----------
def near_exact(X, Y, i, j):
    dx = X - ((2 * i + j) << 39)
    P = dx * dx + Y * Y + 3 * j * j * (1 << 78) - (1 << 80)
    Q = Y * j * (1 << 40)
    if Q >= 0:
        return P < 0 or P * P < 3 * Q * Q
    return P < 0 and P * P > 3 * Q * Q


_DJ = np.repeat(np.arange(-2, 4, dtype=np.int64), 2)[None, :]
_DI = np.tile(np.arange(0, 2, dtype=np.int64), 6)[None, :]


def near_sites(X, Y):
    """distinct sites at distance < 1 from at least one of the vectors (X, Y) (int64 arrays, |.| <= 2^47); returns (I, J)."""
    X = X.reshape(-1, 1)
    Y = Y.reshape(-1, 1)
    J = (((Y >> 20) * 1210791) >> 40) + _DJ
    I = ((X - (J << 39)) >> 40) + _DI
    x1 = (X - ((2 * I + J) << 39)) >> 12
    y1 = (Y - J * S39) >> 12
    q = x1 * x1 + y1 * y1
    one = 1 << 56
    mar = 1 << 32
    ok = q < one - mar
    amb = ~ok & (q <= one + mar)
    if amb.any():
        r, c = np.nonzero(amb)
        for a, b in zip(r.tolist(), c.tolist()):
            if near_exact(int(X[a, 0]), int(Y[a, 0]), int(I[a, b]), int(J[a, b])):
                ok[a, b] = True
    code = np.unique((I[ok] + 1024) * 4096 + (J[ok] + 1024))
    return code // 4096 - 1024, code % 4096 - 1024


# ---------- certificate ----------
def isint(x):
    return type(x) is int


class Cert:
    def __init__(self, d):
        if not isinstance(d, dict) or d.get('unit') != U:
            raise BadFile('unit must be 40')
        self.T, self.cells = d['templates'], d['cells']
        for t, T in enumerate(self.T):
            for name, lim in (('R', 128), ('A', LIM)):
                for p in T[name]:
                    if len(p) != 2 or not (isint(p[0]) and isint(p[1])) or max(abs(p[0]), abs(p[1])) > lim:
                        raise BadFile(f'template {t}: bad entry {p} in {name}')
        for n, c in enumerate(self.cells):
            if not (isint(c['m0']) and isint(c['m1'])):
                raise BadFile(f'cell {n}: m0, m1 not integers')
            for w in c['w']:
                if len(w) != 3 or not all(isint(x) for x in w) or not 0 <= w[0] < len(self.T) or max(abs(w[1]), abs(w[2])) > LIM:
                    raise BadFile(f'cell {n}: bad window {w}')
        self.g = [len(T['A']) - len(T['R']) for T in self.T]
        self.cache, self.ecache = {}, {}

    def arr(self, t):
        a = np.array(self.T[t]['A'], dtype=np.int64).reshape(-1, 2)
        return a[:, 0], a[:, 1]

    def E(self, t):
        r = self.ecache.get(t)
        if r is None:
            I, J = near_sites(*self.arr(t))
            Z = {tuple(z) for z in self.T[t]['R']}
            keep = np.array([(i, j) not in Z for i, j in zip(I.tolist(), J.tolist())], dtype=bool)
            r = self.ecache[t] = (I[keep], J[keep]) if len(I) else (I, J)
        return r

    def K(self, t1, t2):
        if t1 > t2:
            I, J = self.K(t2, t1)
            return -I, -J
        r = self.cache.get((t1, t2))
        if r is None:
            X1, Y1 = self.arr(t1)
            X2, Y2 = self.arr(t2)
            I, J = near_sites((X1[:, None] - X2[None, :]).ravel(), (Y1[:, None] - Y2[None, :]).ravel())
            if len(self.cache) > 30000:
                self.cache.clear()
            r = self.cache[(t1, t2)] = (I.astype(np.int16), J.astype(np.int16))
        return r[0].astype(np.int64), r[1].astype(np.int64)


class Fails:
    def __init__(self, show):
        self.n, self.show, self.msg, self.kinds = 0, show, [], {}

    def add(self, kind, msg):
        self.n += 1
        self.kinds[kind] = self.kinds.get(kind, 0) + 1
        if len(self.msg) < self.show:
            self.msg.append(f'{kind}: {msg}')


def check_cells(cells, F):
    good = []
    for n, c in enumerate(cells):
        if not 0 <= c['m0'] < c['m1'] <= MTOP:
            F.add('CELL', f'cell {n} = [{c["m0"]}, {c["m1"]}] not a cell inside [0, 4800]')
        else:
            good.append((c['m0'], c['m1'], n))
    good.sort()
    for a, b in zip(good, good[1:]):         # sorted by m0: neighbours disjoint => all disjoint
        if b[0] < a[1]:
            F.add('CELL', f'cells {a[2]} and {b[2]} overlap')


def check_template(C, t, F):                  # (T)
    T = C.T[t]
    if len({tuple(z) for z in T['R']}) != len(T['R']):
        F.add('T', f'template {t}: a removed site is listed twice')
    if C.g[t] < 1:
        F.add('T', f'template {t}: gain {C.g[t]} < 1')
    A = T['A']
    for a in range(len(A)):
        xa, ya = A[a]
        for b in range(a):
            if (xa - A[b][0]) ** 2 + (ya - A[b][1]) ** 2 < 1 << 80:
                F.add('T', f'template {t}: added points {b} and {a} at distance < 1')


def check_w1(C, n, m0, m1, cell, F):
    for q, (t, LO, HI) in enumerate(C.cells[n]['w']):
        where = f'cell {n} [{m0},{m1}] window {q} (template {t})'
        if not 0 <= LO < HI:
            F.add('W1', f'{where}: not 0 <= lo < hi')
        for X, Y in C.T[t]['A']:
            if range_pt(X, Y, m0, m1)[1] > LO << PB:
                F.add('W1', f'{where}: added point ({X},{Y}) above lo')
        I, J = C.E(t)
        bad = np.nonzero(cell.sites(I, J)[0] < (HI << (SH - U)))[0]
        for b in bad.tolist():
            i, j = int(I[b]), int(J[b])
            if range_site(i, j, m0, m1)[0] < HI << PB:
                F.add('W1', f'{where}: kept site ({i},{j}) below hi')


def w2_ok(LO1, HI1, LO2, HI2, i, j, m0, m1):
    a, b = range_site(i, j, m0, m1)
    return (HI1 - LO2) << PB <= a or (LO1 - HI2) << PB >= b


def check_w2(entries, Kfun, n, m0, m1, cell, F):
    """entries: list of (t, LO, HI); Kfun(t1, t2) -> arrays I, J."""
    Is, Js, A, B, who = [], [], [], [], []
    for p, (t1, L1, H1) in enumerate(entries):
        for q in range(p, len(entries)):
            t2, L2, H2 = entries[q]
            I, J = Kfun(t1, t2)
            if p == q:
                nz = (I != 0) | (J != 0)
                I, J = I[nz], J[nz]
            Is.append(I)
            Js.append(J)
            A.append(np.full(len(I), (H1 - L2) << (SH - U), dtype=np.int64))
            B.append(np.full(len(I), (L1 - H2) << (SH - U), dtype=np.int64))
            who.append((p, q, len(I)))
    if not Is:
        return
    I, J = np.concatenate(Is), np.concatenate(Js)
    if not len(I):
        return
    lo, hi = cell.sites(I, J)
    bad = np.nonzero(~((np.concatenate(A) <= lo) | (np.concatenate(B) >= hi)))[0].tolist()
    if bad:
        ends = np.cumsum([w[2] for w in who])
        for b in bad:
            p, q, _ = who[int(np.searchsorted(ends, b, side='right'))]
            (t1, L1, H1), (t2, L2, H2) = entries[p], entries[q]
            i, j = int(I[b]), int(J[b])
            if not w2_ok(L1, H1, L2, H2, i, j, m0, m1):
                F.add('W2', f'cell {n} [{m0},{m1}] windows {p},{q} (templates {t1},{t2}) clash at c = ({i},{j})')


def run_part(path, i, n, show):
    C = Cert(json.load(open(path, encoding='utf-8')))
    F = Fails(show)
    if i == 0:
        check_cells(C.cells, F)
    order = sorted(range(len(C.cells)), key=lambda c: C.cells[c]['m0'])
    # contiguous blocks keep the K-cache useful; interleaving in blocks of 8 balances the load
    mine = [c for k, c in enumerate(order) if (k // 8) % n == i]
    seen = set()
    nw = 0
    for c in mine:
        m0, m1 = C.cells[c]['m0'], C.cells[c]['m1']
        ent = [tuple(w) for w in C.cells[c]['w']]
        nw += len(ent)
        for t in {w[0] for w in ent} - seen:
            seen.add(t)
            check_template(C, t, F)
        if not 0 <= m0 < m1 <= MTOP:
            continue                      # already a CELL failure (part 0)
        cell = Cell(m0, m1)
        check_w1(C, c, m0, m1, cell, F)
        check_w2(ent, C.K, c, m0, m1, cell, F)
    return F.n, F.kinds, F.msg, len(mine), nw


def _star(a):
    return run_part(*a)


def dec_floor(num, den, dig):             # num/den >= 0 floored to dig decimals
    v = num * 10 ** dig // den
    s = str(v).rjust(dig + 1, '0')
    return s[:-dig] + '.' + s[-dig:]


def dec_ceil(num, den, dig):
    v = -(-num * 10 ** dig // den)
    s = str(v).rjust(dig + 1, '0')
    return s[:-dig] + '.' + s[-dig:]


def sqrt3_floor(num, den, dig):           # sqrt3*num/den floored
    v = isqrt(3 * (num * 10 ** dig) ** 2) // den
    s = str(v).rjust(dig + 1, '0')
    return s[:-dig] + '.' + s[-dig:]


def sums(C):
    S = G = W = Gc = 0
    r2 = rw = 0
    used = set()
    bins = [0] * 15
    cov = [0] * 15
    for c in C.cells:
        w = c['m1'] - c['m0']
        s = sum(C.g[t] * (H - L) for t, L, H in c['w'])
        g = sum(C.g[t] for t, _, _ in c['w'])
        S += w * s
        G += w * g
        W += s
        Gc += g
        for t, L, H in c['w']:
            used.add(t)
            rw = max(rw, L, H)
        for b in range(15):
            o = min(c['m1'], 320 * (b + 1)) - max(c['m0'], 320 * b)
            if o > 0:
                bins[b] += o * s
                cov[b] += o
    for t in used:
        for X, Y in C.T[t]['A']:
            r2 = max(r2, X * X + Y * Y)
    return dict(S=S, G=G, W=W, Gc=Gc, r=max(csqrt(r2), rw), bins=bins, cov=cov, used=len(used))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('--part', nargs=2, type=int, default=None)
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--json')
    ap.add_argument('--max-show', type=int, default=10)
    a = ap.parse_args(argv)
    raw = open(a.cert, 'rb').read()
    try:
        C = Cert(json.loads(raw))
        if a.part:
            i, n = a.part
            if not 0 <= i < n:
                raise BadFile('bad --part')
            res = [run_part(a.cert, i, n, a.max_show)]
        elif a.jobs > 1:
            import multiprocessing as mp
            with mp.Pool(a.jobs) as pool:
                res = pool.map(_star, [(a.cert, i, a.jobs, a.max_show) for i in range(a.jobs)])
        else:
            res = [run_part(a.cert, 0, 1, a.max_show)]
    except (BadFile, KeyError, TypeError, ValueError) as e:
        print(f'NOT DECIDED, file outside the format or limits: {type(e).__name__}: {e}')
        return 2
    nf = sum(r[0] for r in res)
    kinds = {}
    for r in res:
        for k, v in r[1].items():
            kinds[k] = kinds.get(k, 0) + v
    msgs = [m for r in res for m in r[2]][:a.max_show]
    s = sums(C)
    scope = f'part {a.part[0]} of {a.part[1]}' if a.part else 'all cells'
    beta = sqrt3_floor(s['S'], 7200 << U, 12)
    print(f'file {a.cert}  sha256 {hashlib.sha256(raw).hexdigest()}')
    print(f'scope: {scope}; cells tested {sum(r[3] for r in res)} of {len(C.cells)}, windows tested {sum(r[4] for r in res)} of {sum(len(c["w"]) for c in C.cells)}, templates used {s["used"]}')
    print(f'FAILED CHECKS: {nf} {kinds if nf else ""}')
    for m in msgs:
        print('  ' + m)
    print(f'S  = {s["S"]} / 2^40  (>= {dec_floor(s["S"], ONE, 9)})')
    print(f'beta_T = sqrt3*S/7200 >= {beta}' + ('' if nf == 0 else '  (VOID: failed checks)'))
    print(f'G  = {s["G"]}')
    print(f'W  = {s["W"]} / 2^40  (<= {dec_ceil(s["W"], ONE, 9)})')
    print(f'Gc = {s["Gc"]}')
    print(f'r  = {s["r"]} / 2^40  (<= {dec_ceil(s["r"], ONE, 9)})')
    print('mean of v per 2-degree bin (rounded down; uncovered tilts count 0):')
    for b in range(15):
        # v mean = (2/sqrt3) * bins/320 = sqrt3 * 2 * bins / 960
        print(f'  {2*b:2d}-{2*b+2:2d} deg  covered {s["cov"][b]:3d}/320  v >= {sqrt3_floor(2 * s["bins"][b], 960 << U, 6)}')
    tot = sum(s['bins'][2:])
    print(f'  mean over 4-30 deg: v >= {sqrt3_floor(2 * tot, (960 * 13) << U, 6)}')
    if a.json:
        json.dump(dict(cert=a.cert, sha256=hashlib.sha256(raw).hexdigest(), scope=scope, failed=nf, kinds=kinds, msgs=msgs, S_num=s['S'], S_den_log2=U,
                       beta_floor=beta, G=s['G'], W_num=s['W'], Gc=s['Gc'], r_num=s['r'], bins_num=s['bins'], cov=s['cov']), open(a.json, 'w', newline='\n'), indent=1)
    return 1 if nf else 0


if __name__ == '__main__':
    sys.exit(main())
