// Referee sk287: a third certifier for condition (C) of FLOOR:MW on the pair of FLOOR2:CERT21.
//
// Claim checked: F(T) <= C ex(T) for every triangle T with sides >= 1 and circumradius <= 1, every turn, every position.
//
// Shape coordinates (new here): the half angles B_i = arccos(L_i/2) in [0, 60 deg].  With side 3 longest, T is admissible iff
//   B_i <= 60,  B1 + B2 + B3 >= 90,  B1 + B2 - B3 <= 90   (degrees): a polytope, and everything is smooth on it, side 2 included.
// Two charts, each with the zero shape at 0:   u_i = 60 - B_i (i = 1, 2) in both;
//   chart 0: u3 = 60 - B3 <= 15        zero shape (1,1,1)
//   chart 1: w = B3 - 30 + u1 + u2     zero shape (1,1,sqrt 3);  used for u3 = 30 + u1 + u2 - w >= 15.
// Fourth variable t, the direction of side 3, full circle.  If the file passes the mirror test on its integers (FLOOR:MIRROR:
// Phi = -Phi o sigma, so F(sigma T) = F(T), and sigma exchanges sides 1 and 2), only u1 <= u2 is covered.
//  Position u: for each box every quantity is a
// trigonometric polynomial in u; on an equilateral triangle of side 1/m a function whose second derivatives are <= M is at most
// (largest value at the three corners) + M/(6 m^2).  Grid m = 32; triangles where that is not enough are cut finer (sides 1/64 .. 1/512).
// (V) second-order Taylor at the box centre + third-order majorant <= 0;
// (H) a box inside the hull [0,b1]x[0,b2]x[0,b3] x (turn interval) on which all three shape derivatives of F - C ex are <= 0
//     is closed, since F - C ex = 0 at the zero shape: f(u) = int_0^1 sum u_i f_i(s u) ds.
// w_k is entire: evaluated from its Fourier series (computed here in 113-bit floats), never through cot.
// Rounding: Taylor data in doubles with the slacks SV, SG, SH below (justified in REVIEW_SK287.md); majorants by outward intervals.
//
// usage: third <coef> <C num of 1024> <threads> [first cell] [last cell] | third <coef> selftest <n>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
#include <quadmath.h>
#include <omp.h>
using namespace std;
typedef __float128 Q;
static const int KM = 21, NN = 75, NT = 2048, ND = 8, NG = 1, MG[NG] = {32}, MX = 32, SF = 16, MF = MX * SF;
static const double PI = 3.14159265358979323846, S3 = 1.7320508075688772935;
static const double SV = 1e-8, SG = 1e-7, SH = 1e-6;
static int K, J, den, lineang;
static int kp[KM], kq[KM];
static double kx[KM], ky[KM], kn[KM];
static double cf[KM][2 + 2 * 3 + 0][2];
static Q an[KM][2 * NN + 1][2];
static double *tab;             // tab[node][d][re/im][k]
static double Wsup[KM][ND + 1]; // sup |w_k^(d)|
static double CC = 1;
#define TAB(n, d, r) (tab + ((size_t)(((n) * ND + (d)) * 2 + (r))) * KM)

// ---------- series ----------
static Q bessel(int m, Q z) { // m >= 0
    Q h = z / 2, t = 1, s = 0;
    for (int i = 1; i <= m; i++) t *= h / i;
    for (int j = 0; j < 80; j++) { s += t; t *= -h * h / ((Q)(j + 1) * (m + j + 1)); }
    return s;
}
static void readcoef(const char *fn) {
    FILE *f = fopen(fn, "r");
    if (!f || fscanf(f, "%d %d %d %d", &K, &J, &den, &lineang) != 4 || K > KM || J != 3) { puts("bad file"); exit(1); }
    for (int k = 0; k < K; k++) {
        if (fscanf(f, "%d %d", &kp[k], &kq[k]) != 2) exit(1);
        for (int i = 0; i < 2 + 2 * J; i++) {
            int a, b;
            if (fscanf(f, "%d %d", &a, &b) != 2) exit(1);
            cf[k][i][0] = (double)a / den; cf[k][i][1] = (double)b / den;
        }
        kx[k] = kp[k]; ky[k] = (2 * kq[k] - kp[k]) / S3; kn[k] = sqrt(kx[k] * kx[k] + ky[k] * ky[k]);
    }
    fclose(f);
}
struct CQ { Q r, i; };
static CQ mul(CQ a, CQ b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static void series() {
    const int NB = 141;
    Q worst = 0, wtail = 0;
    for (int k = 0; k < K; k++) {
        Q X = kp[k], Y = (2 * kq[k] - kp[k]) / sqrtq((Q)3), z = M_PIq * sqrtq(X * X + Y * Y), ph = atan2q(Y, X);
        vector<CQ> s(2 * NB + 61, CQ{0, 0}), g(2 * NB + 61, CQ{0, 0}), a(2 * NB + 61, CQ{0, 0});
        auto id = [&](int n) { return n + NB + 30; };
        for (int m = -NB; m <= NB; m += 2) {
            Q b = bessel(abs(m), z); if (m < 0) b = -b;
            // i^(m-1), m odd: +-1
            int e = ((m - 1) / 2) % 2; Q sg = e ? -1 : 1;
            s[id(m)] = {sg * b * cosq(m * ph), -sg * b * sinq(m * ph)};
        }
        CQ c = {(Q)llround(cf[k][0][0] * den) / den, (Q)llround(cf[k][0][1] * den) / den};
        CQ ic3 = {-3 * c.i, 3 * c.r};
        for (int n = NB; n >= -NB; n -= 2) {
            CQ t = {s[id(n)].r + s[id(n + 6)].r, s[id(n)].i + s[id(n + 6)].i};
            t = mul(ic3, t); g[id(n)] = {g[id(n + 6)].r + t.r, g[id(n + 6)].i + t.i};
        }
        for (int n = -NB; n <= NB; n += 2) {
            CQ v = g[id(n)];
            auto add = [&](CQ co, CQ sv) { CQ t = mul(co, sv); v.r += t.r; v.i += t.i; };
            add({cf[k][1][0], cf[k][1][1]}, s[id(n)]);
            for (int j = 1; j <= J; j++) {
                CQ al = {cf[k][1 + j][0], cf[k][1 + j][1]}, be = {cf[k][1 + J + j][0], cf[k][1 + J + j][1]};
                CQ bi = {be.i / 2, -be.r / 2}; // be/(2i)
                if (n - 6 * j >= -NB) add({al.r / 2 + bi.r, al.i / 2 + bi.i}, s[id(n - 6 * j)]);
                if (n + 6 * j <= NB) add({al.r / 2 - bi.r, al.i / 2 - bi.i}, s[id(n + 6 * j)]);
            }
            a[id(n)] = v;
        }
        for (int n = -NB; n <= NB; n += 2) {
            Q m = hypotq(a[id(n)].r, a[id(n)].i);
            if (abs(n) > NN) wtail += m * powq((Q)abs(n), 8);
        }
        for (int d = 0; d <= ND; d++) {
            Q t = 0;
            for (int n = -NN; n <= NN; n += 2) t += hypotq(a[id(n)].r, a[id(n)].i) * powq((Q)abs(n), d);
            Wsup[k][d] = (double)t * (1 + 1e-12) + 1e-15;
        }
        for (int n = -NN; n <= NN; n += 2) { an[k][n + NN][0] = a[id(n)].r; an[k][n + NN][1] = a[id(n)].i; }
        for (int i = 0; i < 24; i++) { // against the definition
            Q t = (Q)(37 + 101 * i) / 173, sr = 0, si = 0;
            for (int n = -NN; n <= NN; n += 2) {
                CQ e = mul(CQ{cosq(n * t), sinq(n * t)}, CQ{an[k][n + NN][0], an[k][n + NN][1]}); sr += e.r; si += e.i;
            }
            Q kr = 3 * c.r * cosq(3 * t) / sinq(3 * t), ki = 3 * c.i * cosq(3 * t) / sinq(3 * t);
            for (int j = 0; j <= J; j++) { kr += cf[k][1 + j][0] * cosq(6 * j * t); ki += cf[k][1 + j][1] * cosq(6 * j * t); }
            for (int j = 1; j <= J; j++) { kr += cf[k][1 + J + j][0] * sinq(6 * j * t); ki += cf[k][1 + J + j][1] * sinq(6 * j * t); }
            Q sn = sinq(M_PIq * (X * cosq(t) + Y * sinq(t)));
            worst = max(worst, hypotq(kr * sn - sr, ki * sn - si));
        }
    }
    // tables of the derivatives at the nodes 2 pi n/NT, sharper sups from the nodes
    tab = (double *)aligned_alloc(64, sizeof(double) * NT * ND * 2 * KM + 64);
    memset(tab, 0, sizeof(double) * NT * ND * 2 * KM);
    vector<Q> cs(NT), sn(NT);
    for (int n = 0; n < NT; n++) { cs[n] = cosq(2 * M_PIq * n / NT); sn[n] = sinq(2 * M_PIq * n / NT); }
#pragma omp parallel for schedule(dynamic)
    for (int n = 0; n < NT; n++)
        for (int k = 0; k < K; k++) {
            CQ v[ND]; for (int d = 0; d < ND; d++) v[d] = {0, 0};
            for (int m = -NN; m <= NN; m += 2) {
                int ix = (int)((((long)m * n) % NT + NT) % NT);
                CQ e = mul(CQ{cs[ix], sn[ix]}, CQ{an[k][m + NN][0], an[k][m + NN][1]});
                for (int d = 0; d < ND; d++) { v[d].r += e.r; v[d].i += e.i; e = CQ{-m * e.i, m * e.r}; }
            }
            for (int d = 0; d < ND; d++) { TAB(n, d, 0)[k] = (double)v[d].r; TAB(n, d, 1)[k] = (double)v[d].i; }
        }
    double rem[3] = {0, 0, 0}, hs = PI / NT * 1.0001;
    for (int k = 0; k < K; k++) {
        rem[0] += 6 * Wsup[k][8] * pow(hs, 8) / 40320; rem[1] += 6 * Wsup[k][8] * pow(hs, 7) / 5040; rem[2] += 6 * Wsup[k][8] * pow(hs, 6) / 720;
        double nx = Wsup[k][8];
        for (int d = ND - 1; d >= 0; d--) {
            double m = 0;
            for (int n = 0; n < NT; n++) m = max(m, hypot(TAB(n, d, 0)[k], TAB(n, d, 1)[k]));
            Wsup[k][d] = min(Wsup[k][d], (m + hs * nx) * (1 + 1e-12) + 1e-14); nx = Wsup[k][d];
        }
    }
    printf("series: |series - definition| <= %.2e, tail sum |a_n| n^8 <= %.2e; Taylor remainders of the tables (summed) %.1e %.1e %.1e\n",
           (double)worst, (double)wtail, rem[0], rem[1], rem[2]);
    if (!(worst < 1e-24 && wtail < 1e-13 && rem[0] < SV / 100 && rem[1] < SG / 1000 && rem[2] < SH / 1000)) { puts("TABLES FAIL"); exit(1); }
}

// ---------- intervals ----------
struct Iv { double l, h; Iv(double a = 0) : l(a), h(a) {} Iv(double a, double b) : l(a), h(b) {} };
static inline Iv wd(double l, double h) { return Iv(l - fabs(l) * 4e-16 - 1e-300, h + fabs(h) * 4e-16 + 1e-300); }
static inline Iv operator+(Iv a, Iv b) { return wd(a.l + b.l, a.h + b.h); }
static inline Iv operator-(Iv a, Iv b) { return wd(a.l - b.h, a.h - b.l); }
static inline Iv operator*(Iv a, Iv b) {
    double x = a.l * b.l, y = a.l * b.h, z = a.h * b.l, w = a.h * b.h;
    return wd(min(min(x, y), min(z, w)), max(max(x, y), max(z, w)));
}
static inline double mag(Iv a) { return max(fabs(a.l), fabs(a.h)); }
static inline double mag(double a) { return fabs(a); }
static Iv inv(Iv a) { if (!(a.l > 0)) return Iv(-1e300, 1e300); return wd(1 / a.h, 1 / a.l); }
static double inv(double a) { return 1 / a; }
static Iv Sin(Iv a) { double m = (a.l + a.h) / 2, r = (a.h - a.l) / 2 * (1 + 1e-15) + 1e-15; double s = sin(m); return Iv(s - r - 1e-15, s + r + 1e-15); }
static Iv Cos(Iv a) { double m = (a.l + a.h) / 2, r = (a.h - a.l) / 2 * (1 + 1e-15) + 1e-15; double s = cos(m); return Iv(s - r - 1e-15, s + r + 1e-15); }
static double Sin(double a) { return sin(a); }
static double Cos(double a) { return cos(a); }
static Iv Acos(Iv a) { return Iv(acos(a.h) - 2e-15, acos(a.l) + 2e-15); }
static double Acos(double a) { return acos(a); }
static Iv Sqrt(Iv a) { return wd(sqrt(a.l), sqrt(a.h)); }
static double Sqrt(double a) { return sqrt(a); }
static bool okcos(Iv a) { return a.l > -.98 && a.h < .98; }
static bool okcos(double a) { return a > -.98 && a < .98; }

// ---------- Taylor algebra in 3 shape variables, normalized coefficients ----------
static int ME[20][3], MI[4][4][4];
static struct PairT { int a, b, c; } P2[400], P3[400];
static int np2, np3;
static void initmono() {
    int n = 0;
    for (int d = 0; d <= 3; d++) for (int i = d; i >= 0; i--) for (int j = d - i; j >= 0; j--) { int k = d - i - j; ME[n][0] = i; ME[n][1] = j; ME[n][2] = k; MI[i][j][k] = n; n++; }
    np2 = np3 = 0;
    for (int a = 0; a < 20; a++) for (int b = 0; b < 20; b++) {
        int e[3], s = 0; for (int i = 0; i < 3; i++) { e[i] = ME[a][i] + ME[b][i]; s += e[i]; }
        if (s <= 3) P3[np3++] = {a, b, MI[e[0]][e[1]][e[2]]};
        if (s <= 2) P2[np2++] = {a, b, MI[e[0]][e[1]][e[2]]};
    }
}
template <class S, int O> struct TJ {
    static const int N = O == 2 ? 10 : 20;
    S c[N];
    TJ(double a = 0) { for (int i = 0; i < N; i++) c[i] = S(0.); c[0] = S(a); }
};
#define TT template <class S, int O> static inline TJ<S, O>
TT operator+(const TJ<S, O> &a, const TJ<S, O> &b) { TJ<S, O> r; for (int i = 0; i < r.N; i++) r.c[i] = a.c[i] + b.c[i]; return r; }
TT operator-(const TJ<S, O> &a, const TJ<S, O> &b) { TJ<S, O> r; for (int i = 0; i < r.N; i++) r.c[i] = a.c[i] - b.c[i]; return r; }
TT operator*(const TJ<S, O> &a, const TJ<S, O> &b) {
    TJ<S, O> r; int n = O == 2 ? np2 : np3; const PairT *p = O == 2 ? P2 : P3;
    for (int i = 0; i < n; i++) r.c[p[i].c] = r.c[p[i].c] + a.c[p[i].a] * b.c[p[i].b];
    return r;
}
TT operator*(const TJ<S, O> &a, S b) { TJ<S, O> r; for (int i = 0; i < r.N; i++) r.c[i] = a.c[i] * b; return r; }
TT comp(const TJ<S, O> &g, S f0, S f1, S f2, S f3) {
    TJ<S, O> d = g, r; d.c[0] = S(0.); r = d * f1; TJ<S, O> d2 = d * d; r = r + d2 * f2; if (O == 3) r = r + (d2 * d) * f3; r.c[0] = f0; return r;
}
TT jsin(const TJ<S, O> &g) { S s = Sin(g.c[0]), c = Cos(g.c[0]); return comp(g, s, c, s * S(-.5), c * (S(-1.) * inv(S(6.)))); }
TT jcos(const TJ<S, O> &g) { S s = Sin(g.c[0]), c = Cos(g.c[0]); return comp(g, c, S(0.) - s, c * S(-.5), s * inv(S(6.))); }
TT jinv(const TJ<S, O> &g) { S i = inv(g.c[0]); return comp(g, i, S(0.) - i * i, i * i * i, S(0.) - i * i * i * i); }
TT jacos(const TJ<S, O> &g) {
    S x = g.c[0], q = inv(S(1.) - x * x), r = Sqrt(q); // r = (1-x^2)^(-1/2)
    return comp(g, Acos(x), S(0.) - r, S(-.5) * x * r * q, S(0.) - (S(1.) + S(2.) * x * x) * r * q * q * inv(S(6.)));
}
struct Pt { double x; };
// geometry: 6 step directions a[i] (without the turn), 12 half phases v[i][h], ex
template <class S, int O> struct Geo { TJ<S, O> a[6], vx[6][2], vy[6][2], ex; };
template <class S, int O> static bool geometry(int chart, const S u[3], Geo<S, O> &g) {
    typedef TJ<S, O> T;
    S th = S(PI) * inv(S(3.)), si = th * S(.5);
    T B[3], c60(0.), x[3];
    for (int i = 0; i < 3; i++) { x[i].c[0] = u[i]; x[i].c[i == 0 ? MI[1][0][0] : i == 1 ? MI[0][1][0] : MI[0][0][1]] = S(1.); }
    c60.c[0] = th;
    B[0] = c60 - x[0]; B[1] = c60 - x[1];
    if (chart == 0) B[2] = c60 - x[2];
    else { T c30(0.); c30.c[0] = si; B[2] = c30 - x[0] - x[1] + x[2]; }
    T L[3], L2[3];
    for (int i = 0; i < 3; i++) { L[i] = jcos(B[i]) * S(2.); L2[i] = L[i] * L[i]; }
    T c1 = (L2[1] + L2[2] - L2[0]) * jinv(L[1] * L[2] * S(2.)), c2 = (L2[0] + L2[2] - L2[1]) * jinv(L[0] * L[2] * S(2.));
    if (!okcos(c1.c[0]) || !okcos(c2.c[0])) return false;
    T A1 = jacos(c1), A2 = jacos(c2), pi(0.); pi.c[0] = S(PI);
    T d[3]; d[2] = T(0.); d[0] = pi - A2; d[1] = pi + A1;
    T V2x = L[2], V3x = L[1] * c1, V3y = L[1] * jsin(A1);
    S third = inv(S(3.)), h = S(.5);
    T cx = (V2x + V3x) * third, cy = V3y * third, mx[3], my[3];
    mx[2] = V2x * h - cx; my[2] = T(0.) - cy; mx[0] = (V2x + V3x) * h - cx; my[0] = V3y * h - cy; mx[1] = V3x * h - cx; my[1] = V3y * h - cy;
    for (int i = 0; i < 3; i++) {
        T p = d[i] + B[i], q = d[i] - B[i];
        T Cp = jcos(p) * h, Sp = jsin(p) * h, Cq = jcos(q) * h, Sq = jsin(q) * h;
        g.a[2 * i] = p; g.a[2 * i + 1] = q;
        // step in direction p goes with the half vectors +- e(q)/2, and the other way round
        g.vx[2 * i][0] = mx[i] + Cq; g.vy[2 * i][0] = my[i] + Sq; g.vx[2 * i][1] = mx[i] - Cq; g.vy[2 * i][1] = my[i] - Sq;
        g.vx[2 * i + 1][0] = mx[i] + Cp; g.vy[2 * i + 1][0] = my[i] + Sp; g.vx[2 * i + 1][1] = mx[i] - Cp; g.vy[2 * i + 1][1] = my[i] - Sp;
    }
    g.ex = V2x * V3y * h; T s(0.); s.c[0] = Sqrt(S(3.)) * S(.25); g.ex = g.ex - s;
    return true;
}
static inline int mi1(int a) { return a == 0 ? MI[1][0][0] : a == 1 ? MI[0][1][0] : MI[0][0][1]; }
static inline int miv(const int *e) { return MI[e[0]][e[1]][e[2]]; }
static const double FAC[4] = {1, 1, 2, 6};
// partial derivative for a list of shape indices
template <class S, int O> static double dmag(const TJ<S, O> &j, int n, const int *ix) {
    int e[3] = {0, 0, 0}; for (int i = 0; i < n; i++) e[ix[i]]++;
    return mag(j.c[miv(e)]) * FAC[e[0]] * FAC[e[1]] * FAC[e[2]];
}
// ---------- third-order majorants on a shape cell: T[a][b][c], indices 0..2 shape, 3 turn ----------
struct T3 { double t[4][4][4]; bool ok; };
static void majorants(int chart, const double lo[3], const double hi[3], T3 &R) {
    Iv u[3]; for (int i = 0; i < 3; i++) u[i] = Iv(lo[i] - 1e-15, hi[i] + 1e-15);
    static thread_local Geo<Iv, 3> g;
    R.ok = geometry<Iv, 3>(chart, u, g);
    if (!R.ok) return;
    memset(R.t, 0, sizeof R.t);
    for (int st = 0; st < 6; st++) for (int h = 0; h < 2; h++) {
        auto ta = [&](int n, const int *ix) { int nt = 0, s[3], m = 0; for (int i = 0; i < n; i++) if (ix[i] == 3) nt++; else s[m++] = ix[i]; if (nt) return (n == 1) ? 1. : 0.; return dmag(g.a[st], m, s); };
        auto va = [&](int n, const int *ix) { int s[3], m = 0; for (int i = 0; i < n; i++) if (ix[i] != 3) s[m++] = ix[i]; return hypot(dmag(g.vx[st][h], m, s), dmag(g.vy[st][h], m, s)) * (1 + 1e-14); };
        for (int a = 0; a < 4; a++) for (int b = a; b < 4; b++) for (int c = b; c < 4; c++) {
            int A[1] = {a}, B[1] = {b}, C[1] = {c}, AB[2] = {a, b}, AC[2] = {a, c}, BC[2] = {b, c}, ABC[3] = {a, b, c};
            double t1 = ta(1, A), t2 = ta(1, B), t3 = ta(1, C), t12 = ta(2, AB), t13 = ta(2, AC), t23 = ta(2, BC), t123 = ta(3, ABC);
            double v1 = va(1, A), v2 = va(1, B), v3 = va(1, C), v12 = va(2, AB), v13 = va(2, AC), v23 = va(2, BC), v123 = va(3, ABC), s = 0;
            for (int k = 0; k < K; k++) {
                double q = 2 * PI * kn[k] * (1 + 1e-14), W0 = Wsup[k][0], W1 = Wsup[k][1], W2 = Wsup[k][2], W3 = Wsup[k][3];
                double e1 = q * v1, e2 = q * v2, e3 = q * v3, e12 = q * v12 + e1 * e2, e13 = q * v13 + e1 * e3, e23 = q * v23 + e2 * e3;
                double e123 = q * (v123 + v12 * e3 + v13 * e2 + v23 * e1) + e1 * e2 * e3;
                double d123 = W3 * t1 * t2 * t3 + W2 * (t12 * t3 + t13 * t2 + t23 * t1) + W1 * t123;
                s += d123 + (W2 * t1 * t2 + W1 * t12) * e3 + (W2 * t1 * t3 + W1 * t13) * e2 + (W2 * t2 * t3 + W1 * t23) * e1
                     + W1 * (t1 * e23 + t2 * e13 + t3 * e12) + W0 * e123;
            }
            R.t[a][b][c] += s * .5;
        }
    }
    for (int a = 0; a < 4; a++) for (int b = a; b < 4; b++) for (int c = b; c < 4; c++) {
        if (c < 3) { int s[3] = {a, b, c}; R.t[a][b][c] += CC * dmag(g.ex, 3, s); }
        double v = R.t[a][b][c] * (1 + 1e-12); if (!(v < 1e200)) R.ok = false;
        R.t[a][b][c] = R.t[a][c][b] = R.t[b][a][c] = R.t[b][c][a] = R.t[c][a][b] = R.t[c][b][a] = v;
    }
}
// ---------- Taylor data at a centre: coefficient arrays G[q][re/im][k], q = 0 value, 1..4 gradient, 5..14 Hessian ----------
static const int HA[10] = {0, 0, 0, 0, 1, 1, 1, 2, 2, 3}, HB[10] = {0, 1, 2, 3, 1, 2, 3, 2, 3, 3};
struct Dat { alignas(64) double G[15][2][KM + 3]; double e[15]; };
static bool taylor(int chart, const double u[3], double t, Dat &D) {
    static thread_local Geo<double, 2> g;
    if (!geometry<double, 2>(chart, u, g)) return false;
    memset(&D, 0, sizeof D);
    double ct = cos(t), sn = sin(t);
    for (int st = 0; st < 6; st++) {
        double ang = g.a[st].c[0] + t, x = ang * (NT / (2 * PI)); long n = lround(x); double dl = ang - n * (2 * PI / NT); int nd = (int)(((n % NT) + NT) % NT);
        alignas(64) double w[3][2][KM + 3];
        for (int r = 0; r < 2; r++) {
            const double *c[ND]; for (int d = 0; d < ND; d++) c[d] = TAB(nd, d, r);
            for (int k = 0; k < K; k++) {
                w[0][r][k] = c[0][k] + dl * (c[1][k] + dl / 2 * (c[2][k] + dl / 3 * (c[3][k] + dl / 4 * (c[4][k] + dl / 5 * (c[5][k] + dl / 6 * (c[6][k] + dl / 7 * c[7][k]))))));
                w[1][r][k] = c[1][k] + dl * (c[2][k] + dl / 2 * (c[3][k] + dl / 3 * (c[4][k] + dl / 4 * (c[5][k] + dl / 5 * (c[6][k] + dl / 6 * c[7][k])))));
                w[2][r][k] = c[2][k] + dl * (c[3][k] + dl / 2 * (c[4][k] + dl / 3 * (c[5][k] + dl / 4 * (c[6][k] + dl / 5 * c[7][k]))));
            }
        }
        double ta[4], tab2[10];
        for (int a = 0; a < 3; a++) ta[a] = g.a[st].c[mi1(a)];
        ta[3] = 1;
        for (int h = 0; h < 10; h++) { int a = HA[h], b = HB[h]; if (b == 3) tab2[h] = 0; else { int e[3] = {0, 0, 0}; e[a]++; e[b]++; tab2[h] = g.a[st].c[miv(e)] * (a == b ? 2 : 1); } }
        for (int hh = 0; hh < 2; hh++) {
            const TJ<double, 2> &VX = g.vx[st][hh], &VY = g.vy[st][hh];
            double X[15], Y[15];
            auto rot = [&](int q, double x0, double y0) { X[q] = ct * x0 - sn * y0; Y[q] = sn * x0 + ct * y0; };
            rot(0, VX.c[0], VY.c[0]);
            for (int a = 0; a < 3; a++) rot(1 + a, VX.c[mi1(a)], VY.c[mi1(a)]);
            X[4] = -Y[0]; Y[4] = X[0];
            for (int h = 0; h < 10; h++) {
                int a = HA[h], b = HB[h];
                if (a == 3) { X[5 + h] = -X[0]; Y[5 + h] = -Y[0]; }
                else if (b == 3) { X[5 + h] = -Y[1 + a]; Y[5 + h] = X[1 + a]; }
                else { int e[3] = {0, 0, 0}; e[a]++; e[b]++; double f = a == b ? 2 : 1; rot(5 + h, VX.c[miv(e)] * f, VY.c[miv(e)] * f); }
            }
            double al = 2 * PI * (X[0] - Y[0] / S3), be = 2 * PI * (2 * Y[0] / S3), pr[13], pi_[13], qr[13], qi[13];
            double c1 = cos(al), s1 = sin(al), c2 = cos(be), s2 = sin(be);
            pr[6] = qr[6] = 1; pi_[6] = qi[6] = 0;
            for (int i = 1; i <= 6; i++) {
                pr[6 + i] = pr[5 + i] * c1 - pi_[5 + i] * s1; pi_[6 + i] = pr[5 + i] * s1 + pi_[5 + i] * c1; pr[6 - i] = pr[6 + i]; pi_[6 - i] = -pi_[6 + i];
                qr[6 + i] = qr[5 + i] * c2 - qi[5 + i] * s2; qi[6 + i] = qr[5 + i] * s2 + qi[5 + i] * c2; qr[6 - i] = qr[6 + i]; qi[6 - i] = -qi[6 + i];
            }
            alignas(64) double Er[KM + 3], Ei[KM + 3], q[3][2][KM + 3], th[15][KM + 3];
            for (int k = 0; k < K; k++) { double a = pr[6 + kp[k]], b = pi_[6 + kp[k]], c = qr[6 + kq[k]], d = qi[6 + kq[k]]; Er[k] = .5 * (a * c - b * d); Ei[k] = .5 * (a * d + b * c); }
            for (int d = 0; d < 3; d++) for (int k = 0; k < K; k++) { q[d][0][k] = w[d][0][k] * Er[k] - w[d][1][k] * Ei[k]; q[d][1][k] = w[d][0][k] * Ei[k] + w[d][1][k] * Er[k]; }
            for (int i = 1; i < 15; i++) for (int k = 0; k < K; k++) th[i][k] = 2 * PI * (kx[k] * X[i] + ky[k] * Y[i]);
            for (int k = 0; k < K; k++) { D.G[0][0][k] += q[0][0][k]; D.G[0][1][k] += q[0][1][k]; }
            for (int a = 0; a < 4; a++) {
                double *gr = D.G[1 + a][0], *gi = D.G[1 + a][1], T = ta[a]; const double *tt = th[1 + a];
                for (int k = 0; k < K; k++) { gr[k] += T * q[1][0][k] - tt[k] * q[0][1][k]; gi[k] += T * q[1][1][k] + tt[k] * q[0][0][k]; }
            }
            for (int h = 0; h < 10; h++) {
                int a = HA[h], b = HB[h]; double *gr = D.G[5 + h][0], *gi = D.G[5 + h][1], T1 = ta[a], T2 = ta[b], T12 = tab2[h];
                const double *x1 = th[1 + a], *x2 = th[1 + b], *x12 = th[5 + h];
                for (int k = 0; k < K; k++) {
                    double m = T1 * x2[k] + T2 * x1[k], z = x1[k] * x2[k];
                    gr[k] += T1 * T2 * q[2][0][k] + T12 * q[1][0][k] - m * q[1][1][k] - x12[k] * q[0][1][k] - z * q[0][0][k];
                    gi[k] += T1 * T2 * q[2][1][k] + T12 * q[1][1][k] + m * q[1][0][k] + x12[k] * q[0][0][k] - z * q[0][1][k];
                }
            }
        }
    }
    D.e[0] = CC * g.ex.c[0];
    for (int a = 0; a < 3; a++) D.e[1 + a] = CC * g.ex.c[mi1(a)];
    for (int h = 0; h < 10; h++) { int a = HA[h], b = HB[h]; if (b < 3) { int e[3] = {0, 0, 0}; e[a]++; e[b]++; D.e[5 + h] = CC * g.ex.c[miv(e)] * (a == b ? 2 : 1); } }
    return true;
}
// ---------- values on the grid (i e(0) + j e(60))/m ----------
static double csx[NG][MX], snx[NG][MX];
alignas(64) static double fc[NG][5][MX], fs[NG][5][MX];
static int fp[KM], fq[KM]; static double fsg[KM];
alignas(64) static double gc[MX][KM + 3], gs[MX][KM + 3];
static void initgrid() {
    for (int j = 0; j < MX; j++) for (int k = 0; k < K; k++) { double a = 2 * PI * (((kq[k] * j) % MX + MX) % MX) / MX; gc[j][k] = cos(a); gs[j][k] = sin(a); }
    for (int k = 0; k < K; k++) { bool n = kp[k] < 0; fp[k] = n ? -kp[k] : kp[k]; fq[k] = n ? -kq[k] : kq[k]; fsg[k] = n ? -1 : 1; if (fp[k] > 4 || abs(fq[k]) > 6) { puts("wave range"); exit(1); } }
    for (int l = 0; l < NG; l++) { int m = MG[l];
        for (int j = 0; j < m; j++) { csx[l][j] = cos(2 * PI * j / m); snx[l][j] = sin(2 * PI * j / m); }
        for (int p = 0; p < 5; p++) for (int i = 0; i < m; i++) { fc[l][p][i] = csx[l][(p * i) % m]; fs[l][p][i] = snx[l][(p * i) % m]; } }
}
static void grid(int, const double G[2][KM + 3], double c0, double *__restrict out) {
    for (int j = 0; j < MX; j++) {
        double Hr[5] = {0}, Hi[5] = {0}; alignas(64) double x[KM + 3], y[KM + 3];
        for (int k = 0; k < K; k++) { x[k] = G[0][k] * gc[j][k] - G[1][k] * gs[j][k]; y[k] = G[0][k] * gs[j][k] + G[1][k] * gc[j][k]; }
        for (int k = 0; k < K; k++) { Hr[fp[k]] += x[k]; Hi[fp[k]] += fsg[k] * y[k]; } // Re(z e^{ia}) = Re(conj z e^{-ia})
        double *__restrict o = out + j * MX;
        for (int i = 0; i < MX; i++)
            o[i] = Hr[0] - c0 + Hr[1] * fc[0][1][i] - Hi[1] * fs[0][1][i] + Hr[2] * fc[0][2][i] - Hi[2] * fs[0][2][i] + Hr[3] * fc[0][3][i] - Hi[3] * fs[0][3][i] + Hr[4] * fc[0][4][i] - Hi[4] * fs[0][4][i];
    }
}
// ---------- one point (I e(0) + J e(60))/MF ----------
static double cf5[MF], sf5[MF];
static inline void phases(int I, int J, double *c, double *s) { for (int k = 0; k < K; k++) { int x = (kp[k] * I + kq[k] * J) & (MF - 1); c[k] = cf5[x]; s[k] = sf5[x]; } }
static inline double at1(const double G[2][KM + 3], const double *c, const double *s) { double v = 0; for (int k = 0; k < K; k++) v += G[0][k] * c[k] - G[1][k] * s[k]; return v; }
// calls f(I, J) at the corners of the cut (factor sf) of each of the two triangles of the coarse cell (i, j) that `need` it; f false stops
template <class N, class FF> static bool refine(int sf, N need, FF f) {
    const int m = MX, st = SF / sf;
    for (int j = 0; j < m; j++) for (int i = 0; i < m; i++) {
        int a = j * m + i, b = j * m + (i + 1) % m, c = ((j + 1) % m) * m + i, d = ((j + 1) % m) * m + (i + 1) % m;
        if (need(a) || need(b) || need(c)) for (int y = 0; y <= sf; y++) for (int x = 0; x + y <= sf; x++) if (!f(i * SF + x * st, j * SF + y * st)) return false;
        if (need(b) || need(c) || need(d)) for (int y = 0; y <= sf; y++) for (int x = sf - y; x <= sf; x++) if (!f(i * SF + x * st, j * SF + y * st)) return false;
    }
    return true;
}
// ---------- boxes ----------
struct Box { int ch; double m[4], r[4]; };
struct Stat { long boxes, vN, v1, v2, hull, drop, grids; double vol; };
static const double D15 = PI / 12, D30 = PI / 6, D60 = PI / 3;
static bool MIR = false;
static bool outside(const Box &b) {
    const double *m = b.m, *r = b.r, e = 1e-12;
    if (MIR && m[0] - r[0] > m[1] + r[1] + e) return true;
    double u1l = m[0] - r[0], u2l = m[1] - r[1], zl = m[2] - r[2], u1h = m[0] + r[0], u2h = m[1] + r[1], zh = m[2] + r[2];
    if (b.ch == 0) return zl > D15 + e || u1l > zh + e || u2l > zh + e;
    return zl > D15 + u1h + u2h + e || zl > D30 + u2h + e || zl > D30 + u1h + e || 2 * (u1l + u2l) > D60 + zh + e || u1l + u2l > D30 + zh + e;
}
static double thirdV(const T3 &T, const double *r) { double s = 0; for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) s += T.t[a][b][c] * r[a] * r[b] * r[c]; return s / 6; }
static inline double phi(double g, double h) { double a = fabs(g); return (h < 0 && a < -h) ? a * a / (-2 * h) : a + h / 2; }
struct Work { Dat D; alignas(64) double v[15][MX * MX]; };
static void moduli(const Dat &D, double nk[15][KM]) { for (int q = 0; q < 15; q++) for (int k = 0; k < K; k++) nk[q][k] = sqrt(D.G[q][0][k] * D.G[q][0][k] + D.G[q][1][k] * D.G[q][1][k]); }
// returns true if closed; else share[] = weight of each variable
static bool testV(const Box &b, const T3 &T, Work &W, Stat &S, double *share) {
    if (!taylor(b.ch, b.m, b.m[3], W.D)) { for (int a = 0; a < 4; a++) share[a] = a < 3 ? b.r[a] : 0; return false; }
    const double *r = b.r; double nk[15][KM]; moduli(W.D, nk);
    double R = r[0] + r[1] + r[2] + r[3], E3 = thirdV(T, r) * (1 + 1e-12) + SV + SG * R + SH * R * R;
    double Mk = 0, n0 = 0, n1 = 0, n2 = 0, hsh[4] = {0, 0, 0, 0};
    for (int k = 0; k < K; k++) {
        double s = nk[0][k], s1 = 0, s2 = 0; for (int a = 0; a < 4; a++) s1 += r[a] * nk[1 + a][k];
        for (int h = 0; h < 10; h++) { double x = r[HA[h]] * r[HB[h]] * nk[5 + h][k] * (HA[h] == HB[h] ? .5 : 1); s2 += x; hsh[HA[h]] += x / 2; hsh[HB[h]] += x / 2; }
        n0 += s; n1 += s1; n2 += s2; Mk += 4 * PI * PI * kn[k] * kn[k] * (s + s1 + s2);
    }
    double e1 = 0, e2 = 0; for (int a = 0; a < 4; a++) e1 += r[a] * fabs(W.D.e[1 + a]); for (int h = 0; h < 10; h++) e2 += r[HA[h]] * r[HB[h]] * fabs(W.D.e[5 + h]) * (HA[h] == HB[h] ? .5 : 1);
    n2 += e2;
    Mk *= 1 + 1e-12;
    if (!(n0 + n1 + n2 + e1 + E3 + Mk + fabs(W.D.e[0]) < 1e9)) { for (int a = 0; a < 4; a++) share[a] = r[a]; return false; } // NaN or overflow never closes
    if (n0 + n1 + n2 + e1 - W.D.e[0] + E3 <= 0) { S.vN++; return true; }
    double tsh[4]; for (int a = 0; a < 4; a++) { tsh[a] = 0; for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) tsh[a] += T.t[a][c][d] * r[a] * r[c] * r[d] / 6; }
    const int n = MX * MX; const double Eg = Mk / (6. * MX * MX); S.grids++;
    static const int dg[4] = {0, 4, 7, 9};
    static thread_local double s1[MX * MX], SS[MX * MX];
    for (int q = 0; q < 5; q++) grid(0, W.D.G[q], W.D.e[q], W.v[q]);
    double best = -1e300; int at = 0;
    for (int i = 0; i < n; i++) s1[i] = W.v[0][i] + r[0] * fabs(W.v[1][i]) + r[1] * fabs(W.v[2][i]) + r[2] * fabs(W.v[3][i]) + r[3] * fabs(W.v[4][i]);
    for (int i = 0; i < n; i++) if (!(s1[i] <= best)) { best = s1[i]; at = i; }
    if (best + n2 + Eg + E3 <= 0) { S.v1++; return true; }
    double g4[4]; for (int a = 0; a < 4; a++) g4[a] = W.v[1 + a][at];
    bool closed = false;
    if (best - n2 + E3 <= 0) {
        for (int h = 0; h < 10; h++) grid(0, W.D.G[5 + h], W.D.e[5 + h], W.v[5 + h]);
        double full = -1e300;
        for (int i = 0; i < n; i++) {
            double z = s1[i] + n2;
            if (!(z + Eg + E3 <= 0)) {
                z = W.v[0][i];
                for (int a = 0; a < 4; a++) z += phi(r[a] * W.v[1 + a][i], r[a] * r[a] * W.v[5 + dg[a]][i]);
                for (int h = 0; h < 10; h++) if (HA[h] != HB[h]) z += r[HA[h]] * r[HB[h]] * fabs(W.v[5 + h][i]);
            }
            SS[i] = z; if (!(z <= full)) { full = z; at = i; }
        }
        for (int a = 0; a < 4; a++) g4[a] = W.v[1 + a][at];
        if (full + Eg + E3 <= 0) { S.v1++; return true; }
        for (int sf = 2; sf <= SF; sf *= 2) {
            double E = Eg / (sf * sf) * (1 + 1e-12) + E3, El = Eg / (SF * SF) + E3; if (full + E > 0) continue;
            bool hopeless = false;
            closed = refine(sf, [&](int i) { return !(SS[i] + Eg + E3 <= 0); }, [&](int I, int J) {
                double c[KM], sn[KM], v[15]; phases(I, J, c, sn);
                for (int q = 0; q < 15; q++) v[q] = at1(W.D.G[q], c, sn) - W.D.e[q];
                double z = v[0]; for (int a = 0; a < 4; a++) z += phi(r[a] * v[1 + a], r[a] * r[a] * v[5 + dg[a]]);
                for (int h = 0; h < 10; h++) if (HA[h] != HB[h]) z += r[HA[h]] * r[HB[h]] * fabs(v[5 + h]);
                if (z + E <= 0) return true;
                if (!(z + El <= 0)) { hopeless = true; for (int a = 0; a < 4; a++) g4[a] = v[1 + a]; }
                return false; });
            if (closed) { S.v2++; return true; }
            if (hopeless) break;
        }
    }
    for (int a = 0; a < 4; a++) share[a] = r[a] * fabs(g4[a]) + hsh[a] + tsh[a] + 1e-9 * r[a];
    return false;
}
// all three shape derivatives <= 0 on [0,b]^3-hull x turn
static bool testH(const Box &b, const T3 &T, Work &W, Stat &S, double *share) {
    Box h = b; for (int a = 0; a < 3; a++) h.m[a] = h.r[a] = (b.m[a] + b.r[a]) / 2 * (1 + 1e-14) + 1e-16;
    if (!taylor(h.ch, h.m, h.m[3], W.D)) return false;
    const double *r = h.r; double nk[15][KM]; moduli(W.D, nk); double R = r[0] + r[1] + r[2] + r[3];
    static const int IX[4][4] = {{0, 1, 2, 3}, {1, 4, 5, 6}, {2, 5, 7, 8}, {3, 6, 8, 9}};
    bool have = false; // second derivatives on the grid
    for (int i = 0; i < 3; i++) {
        double M = 0, e3 = 0;
        for (int k = 0; k < K; k++) { double s = nk[1 + i][k]; for (int c = 0; c < 4; c++) s += r[c] * nk[5 + IX[i][c]][k]; M += 4 * PI * PI * kn[k] * kn[k] * s; }
        for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) e3 += .5 * r[c] * r[d] * T.t[i][c][d];
        double fin = fabs(W.D.e[1 + i]); for (int h2 = 0; h2 < 10; h2++) fin += fabs(W.D.e[5 + h2]);
        if (!(e3 + M + fin < 1e9)) { for (int c = 0; c < 4; c++) share[c] = r[c]; return false; } // NaN or overflow never closes
        const double E = e3 * (1 + 1e-12) + SG + SH * R, Eg = M / (6. * MX * MX) * (1 + 1e-12); const int n = MX * MX;
        static thread_local double SS[MX * MX]; double best = -1e300, w5[4] = {0, 0, 0, 0}; int at = 0;
        if (!have) { for (int h2 = 0; h2 < 10; h2++) grid(0, W.D.G[5 + h2], W.D.e[5 + h2], W.v[5 + h2]); have = true; S.grids++; }
        grid(0, W.D.G[1 + i], W.D.e[1 + i], W.v[1 + i]);
        for (int p = 0; p < n; p++) { double z = W.v[1 + i][p]; for (int c = 0; c < 4; c++) z += r[c] * fabs(W.v[5 + IX[i][c]][p]); SS[p] = z; if (!(z <= best)) { best = z; at = p; } }
        for (int c = 0; c < 4; c++) w5[c] = W.v[5 + IX[i][c]][at];
        bool ok = best + E + Eg <= 0;
        for (int sf = 2; sf <= SF && !ok; sf *= 2) {
            double Ef = E + Eg / (sf * sf), El = E + Eg / (SF * SF); if (best + Ef > 0) continue;
            bool hopeless = false;
            ok = refine(sf, [&](int p) { return !(SS[p] + E + Eg <= 0); }, [&](int I, int J) {
                double c[KM], sn[KM], v[4]; phases(I, J, c, sn);
                double z = at1(W.D.G[1 + i], c, sn) - W.D.e[1 + i]; for (int a = 0; a < 4; a++) { v[a] = at1(W.D.G[5 + IX[i][a]], c, sn) - W.D.e[5 + IX[i][a]]; z += r[a] * fabs(v[a]); }
                if (z + Ef <= 0) return true;
                if (!(z + El <= 0)) { hopeless = true; for (int a = 0; a < 4; a++) w5[a] = v[a]; }
                return false; });
            if (hopeless) break;
        }
        if (!ok) { for (int c = 0; c < 4; c++) { share[c] = r[c] * fabs(w5[c]); for (int d = 0; d < 4; d++) share[c] += .5 * r[c] * r[d] * T.t[i][c][d]; } return false; }
    }
    return true;
}
static const int NL = 14;
static T3 HT[2][NL]; static double HL[NL];
static volatile bool failed = false;
static bool run(Box b0, const T3 &T, Work &W, Stat &S, long cap) {
    vector<Box> st(1, b0);
    while (!st.empty()) {
        if (failed) return false;
        Box b = st.back(); st.pop_back(); S.boxes++;
        double vol = 16 * b.r[0] * b.r[1] * b.r[2] * b.r[3];
        if (outside(b)) { S.drop++; S.vol += vol; continue; }
        double share[4]; bool done = false, touch = b.m[0] - b.r[0] <= 0 && b.m[1] - b.r[1] <= 0 && b.m[2] - b.r[2] <= 0, sh = false;
        double top = max(b.m[0] + b.r[0], max(b.m[1] + b.r[1], b.m[2] + b.r[2]));
        double rs = max(b.r[0], max(b.r[1], b.r[2]));
        if (top <= HL[0] && (touch || top <= 6 * rs)) { // the hull does not shrink with the shape box: try it on large boxes only
            int l = 0; while (l + 1 < NL && HL[l + 1] >= top) l++;
            if (HT[b.ch][l].ok && testH(b, HT[b.ch][l], W, S, share)) { S.hull++; done = true; } else if (touch) sh = true;
        }
        if (!done && !touch && T.ok && testV(b, T, W, S, share)) done = true;
        if (done) { S.vol += vol; continue; }
        if (!T.ok && !sh) { share[3] = 0; for (int a = 0; a < 3; a++) share[a] = b.r[a]; }
        int ax = 0; for (int a = 1; a < 4; a++) if (share[a] > share[ax]) ax = a;
        if (b.r[ax] < 1e-7 || S.boxes > cap) {
#pragma omp critical
            { if (!failed) printf("OPEN chart %d centre %.9g %.9g %.9g %.9g half %.3g %.3g %.3g %.3g\n", b.ch, b.m[0], b.m[1], b.m[2], b.m[3], b.r[0], b.r[1], b.r[2], b.r[3]); failed = true; }
            return false;
        }
        Box c = b; c.r[ax] = b.r[ax] / 2; c.m[ax] = b.m[ax] - c.r[ax]; st.push_back(c); c.m[ax] = b.m[ax] + c.r[ax]; st.push_back(c);
    }
    return true;
}
// ---------- the definition, for the self-test ----------
static double wdef(int k, double t, double &im) {
    double s = sin(PI * (kx[k] * cos(t) + ky[k] * sin(t))), c = cos(3 * t) / sin(3 * t), r = 3 * cf[k][0][0] * c; im = 3 * cf[k][0][1] * c;
    for (int j = 0; j <= J; j++) { r += cf[k][1 + j][0] * cos(6 * j * t); im += cf[k][1 + j][1] * cos(6 * j * t); }
    for (int j = 1; j <= J; j++) { r += cf[k][1 + J + j][0] * sin(6 * j * t); im += cf[k][1 + J + j][1] * sin(6 * j * t); }
    im *= s; return r * s;
}
static double Phi(double px, double py, double qx, double qy) {
    double dx = qx - px, dy = qy - py, L = hypot(dx, dy), t = atan2(dy, dx), B = acos(min(1., L / 2)), mx = (px + qx) / 2, my = (py + qy) / 2, s = 0;
    for (int k = 0; k < K; k++) {
        double i1, i2, r1 = wdef(k, t + B, i1), r2 = wdef(k, t - B, i2), c1 = cos(PI * (kx[k] * cos(t - B) + ky[k] * sin(t - B))), c2 = cos(PI * (kx[k] * cos(t + B) + ky[k] * sin(t + B)));
        double a = 2 * PI * (kx[k] * mx + ky[k] * my); s += (r1 * c1 + r2 * c2) * cos(a) - (i1 * c1 + i2 * c2) * sin(a);
    }
    return s;
}
// f = F - C ex at chart point, turn, position (of the centroid), from the sides alone
static double fdef(int ch, const double *u, double t, double x, double y) {
    double B[3] = {D60 - u[0], D60 - u[1], ch ? D30 - u[0] - u[1] + u[2] : D60 - u[2]}, L[3]; for (int i = 0; i < 3; i++) L[i] = 2 * cos(B[i]);
    double X = (L[1] * L[1] + L[2] * L[2] - L[0] * L[0]) / (2 * L[2]), Yy = sqrt(L[1] * L[1] - X * X), c = cos(t), s = sin(t);
    double V[3][2] = {{0, 0}, {L[2] * c, L[2] * s}, {X * c - Yy * s, X * s + Yy * c}}, cx = (V[1][0] + V[2][0]) / 3, cy = (V[1][1] + V[2][1]) / 3, F = 0;
    for (int i = 0; i < 3; i++) { V[i][0] += x - cx; V[i][1] += y - cy; }
    for (int i = 0; i < 3; i++) F += Phi(V[i][0], V[i][1], V[(i + 1) % 3][0], V[(i + 1) % 3][1]);
    return F - CC * (L[2] * Yy / 2 - S3 / 4);
}
// kappa'_{sk} = c, -alpha, beta of k; and the wave -k with kappa stands for k with -conj kappa
static bool mirror() {
    for (int k = 0; k < K; k++) {
        int p = kp[k], q = kq[k], P = lineang == 90 ? -p : p, Q2 = lineang == 90 ? q - p : p - q; bool ok = false;
        if (lineang != 90 && lineang != 0) return false;
        for (int l = 0; l < K; l++) for (int sg = 1; sg >= -1; sg -= 2) if (kp[l] == sg * P && kq[l] == sg * Q2) {
            bool e = true;
            for (int i = 0; i < 2 + 2 * J; i++) {
                double f = (i >= 1 && i <= 1 + J) ? -1 : 1, re = f * cf[k][i][0], im = f * cf[k][i][1]; if (sg < 0) re = -re;
                if (cf[l][i][0] != re || cf[l][i][1] != im) e = false;
            }
            if (e) ok = true;
        }
        if (!ok) return false;
    }
    return true;
}
static double rnd() { return rand() / (RAND_MAX + 1.0); }
static void selftest(int n) {
    srand(287); static Work W; Stat S = {}; double ev = 0, worst = -1e300, wt = 0; long bad = 0, used = 0, cl = 0, hu = 0;
    for (int it = 0; it < n; it++) {
        Box b; b.ch = it & 1; double sc = pow(10, -3 * rnd());
        for (int a = 0; a < 3; a++) { b.m[a] = (b.ch ? (a == 2 ? 1. : .6) : .26) * rnd() * (it % 3 ? 1 : sc); b.r[a] = min(b.m[a], .012 * pow(10, -2 * rnd())); }
        b.m[3] = 2 * PI * rnd(); b.r[3] = .012 * pow(10, -2 * rnd());
        if (outside(b)) continue;
        double lo[3], hi[3]; for (int a = 0; a < 3; a++) { lo[a] = b.m[a] - b.r[a]; hi[a] = b.m[a] + b.r[a]; }
        T3 T; majorants(b.ch, lo, hi, T); if (!T.ok) continue; double share[4]; used++;
        // point data against the definition, and derivatives against differences
        taylor(b.ch, b.m, b.m[3], W.D);
        double x = rnd(), y = rnd(), px = x + y / 2, py = y * S3 / 2;
        auto ev1 = [&](int q) { double s = -W.D.e[q]; for (int k = 0; k < K; k++) { double a = 2 * PI * (kp[k] * x + kq[k] * y); s += W.D.G[q][0][k] * cos(a) - W.D.G[q][1][k] * sin(a); } return s; };
        ev = max(ev, fabs(ev1(0) - fdef(b.ch, b.m, b.m[3], px, py)));
        for (int s = 0; s < 40; s++) { // Taylor polynomial + majorant against the definition
            double z[4], y0[4]; for (int a = 0; a < 4; a++) { y0[a] = b.r[a] * (s < 16 ? ((s >> a) & 1 ? 1 : -1) : 2 * rnd() - 1); z[a] = b.m[a] + y0[a]; }
            double p = ev1(0), e3 = 0; for (int a = 0; a < 4; a++) p += y0[a] * ev1(1 + a);
            for (int h = 0; h < 10; h++) p += y0[HA[h]] * y0[HB[h]] * ev1(5 + h) * (HA[h] == HB[h] ? .5 : 1);
            for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) e3 += T.t[a][c][d] * fabs(y0[a] * y0[c] * y0[d]) / 6;
            double f = fdef(b.ch, z, z[3], px, py); if (fabs(f - p) > e3 + 1e-9) bad++; if (e3 > 1e-7) wt = max(wt, fabs(f - p) / e3);
        }
        bool c = testV(b, T, W, S, share), h = false; if (c) cl++;
        if (hi[0] <= HL[0] && hi[1] <= HL[0] && hi[2] <= HL[0] && HT[b.ch][0].ok) { h = testH(b, HT[b.ch][0], W, S, share); if (h) hu++; }
        if (c || h) for (int s = 0; s < 200; s++) { double z[4]; for (int a = 0; a < 4; a++) z[a] = b.m[a] + b.r[a] * (2 * rnd() - 1); double f = fdef(b.ch, z, z[3], rnd() * 2, rnd() * 2); worst = max(worst, f); if (f > 1e-11) bad++; }
    }
    printf("selftest: %ld boxes; value against the definition <= %.2e; largest |f - Taylor|/majorant %.3f; closed by V %ld, by H %ld, largest f sampled there %.3e; violations %ld\n", used, ev, wt, cl, hu, worst, bad);
}
int main(int ac, char **av) {
    setvbuf(stdout, 0, _IOLBF, 0);
    if (ac < 4) { puts("usage"); return 1; }
    readcoef(av[1]); initmono();
    bool self = !strcmp(av[2], "selftest"); if (!self) CC = atof(av[2]) / 1024; int thr = self ? 1 : atoi(av[3]); omp_set_num_threads(self ? 4 : thr);
    series(); initgrid(); for (int i = 0; i < MF; i++) { cf5[i] = cos(2 * PI * i / MF); sf5[i] = sin(2 * PI * i / MF); }
    HL[0] = .125; for (int i = 1; i < NL; i++) HL[i] = HL[i - 1] / 2;
    for (int c = 0; c < 2; c++) for (int i = 0; i < NL; i++) { double lo[3] = {0, 0, 0}, hi[3] = {HL[i], HL[i], HL[i]}; majorants(c, lo, hi, HT[c][i]); }
    if (self) { selftest(atoi(av[3])); return 0; }
    MIR = mirror(); printf("mirror line %d deg: %s\n", lineang, MIR ? "holds on the integers, u1 <= u2 covered" : "fails, full range covered");
    const double w0 = 1. / 32; struct Cell { int ch; double lo[3], w; }; vector<Cell> cells; vector<T3> TC; double volc = 0;
    for (int c = 0; c < 2; c++) for (int i = 0; i < 27; i++) for (int j = 0; j < 27; j++) for (int k = 0; k < 54; k++) { // [0, .84]^2 x [0, 1.68]
        vector<Cell> st(1, Cell{c, {i * w0, j * w0, k * w0}, w0});
        while (!st.empty()) { // a cell on which the interval geometry fails is cut into 8
            Cell z = st.back(); st.pop_back(); double w = z.w, hi[3];
            Box b; b.ch = c; for (int a = 0; a < 3; a++) { b.m[a] = z.lo[a] + w / 2; b.r[a] = w / 2; hi[a] = z.lo[a] + w; } b.m[3] = b.r[3] = 0;
            if (outside(b)) continue;
            T3 T; majorants(c, z.lo, hi, T);
            if (T.ok) { cells.push_back(z); TC.push_back(T); volc += w * w * w; continue; }
            if (w < 1. / 1000) { puts("NOT CLOSED: a cell never passes the interval geometry"); return 2; }
            for (int q = 0; q < 8; q++) { Cell y = z; y.w = w / 2; for (int a = 0; a < 3; a++) y.lo[a] += ((q >> a) & 1) * w / 2; st.push_back(y); }
        }
    }
    int c0 = ac > 4 ? atoi(av[4]) : 0, c1 = ac > 5 ? atoi(av[5]) : (int)cells.size(); c1 = min(c1, (int)cells.size());
    printf("%s: %d waves, C = %.0f/1024, %zu shape cells of side at most 1/32, running %d to %d, %d threads\n", av[1], K, CC * 1024, cells.size(), c0, c1, thr);
    if (cells.size() != TC.size() || !(volc > 0)) return 1;
    Stat A = {}; const int NTU = 32; double tw = (2 * PI + 1e-9) / NTU, t0 = omp_get_wtime(); long done = 0, tot = (long)(c1 - c0) * NTU;
    if (tot % 7919 == 0) { puts("item order is not a permutation"); return 1; }
#pragma omp parallel
    {
        Work *W = (Work *)aligned_alloc(64, (sizeof(Work) + 63) / 64 * 64); Stat S = {};
#pragma omp for schedule(dynamic)
        for (long q = 0; q < tot; q++) {
            if (failed) continue;
            int i = c0 + (int)((q * 7919) % tot / NTU), t = (int)((q * 7919) % tot % NTU); Box b; b.ch = cells[i].ch;
            for (int a = 0; a < 3; a++) { b.r[a] = cells[i].w / 2; b.m[a] = cells[i].lo[a] + b.r[a]; }
            b.m[3] = (t + .5) * tw; b.r[3] = tw / 2 * (1 + 1e-12);
            run(b, TC[i], *W, S, 2000000000L);
#pragma omp critical
            { done++; if (done % (tot / 20 + 1) == 0) printf("  %ld of %ld items, %.0f s\n", done, tot, omp_get_wtime() - t0); }
        }
#pragma omp critical
        { A.boxes += S.boxes; A.vN += S.vN; A.v1 += S.v1; A.v2 += S.v2; A.hull += S.hull; A.drop += S.drop; A.grids += S.grids; A.vol += S.vol; }
        free(W);
    }
    double vt = 0; for (int i = c0; i < c1; i++) vt += cells[i].w * cells[i].w * cells[i].w * 2 * PI;
    printf("boxes %ld: closed by norms %ld, grid 32 %ld, finer grid %ld, hull %ld, outside %ld; leaf volume / volume = %.9f; %.0f s\n", A.boxes, A.vN, A.v1, A.v2, A.hull, A.drop, A.vol / vt, omp_get_wtime() - t0);
    long leaves = A.vN + A.v1 + A.v2 + A.hull + A.drop;
    bool ok = !failed && done == tot && 2 * leaves - tot == A.boxes && tot > 0;
    printf("%s: F <= %.0f/1024 ex, cells %d to %d of %zu\n", ok ? "CLOSED" : "NOT CLOSED", CC * 1024, c0, c1, cells.size());
    return ok ? 0 : 2;
}
