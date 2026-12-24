// Push FLOOR2, item 4, main certificate: F(T) <= C ex(T) for every admissible triangle T (sides >= 1, circumradius <= 1), every turn, every position,
// for one member of FLOOR:MW's family (waves of K dual vectors k = (p, q), p = k.e(0), q = k.e(60)), coefficients integers / den.
// Second-order Taylor enclosures (cert.cpp is the first-order version).  Credit: Codex's PhaseFloor.cs for the parametrization of triangles by angles, the two
// charts and the use of monotone faces near the two zero shapes.
//
// SHAPES.  Angles A_i = alpha + (pi/2) d_i, d_i >= 0, s = d1 + d2 + d3 <= 1, alpha = (pi/6)(2 - s); sides L_i = sin A_i / sin alpha.  Every admissible triangle is one of
// these.  Counterclockwise edges at t, t + pi - A3, t + pi + A2 with lengths L1, L2, L3.  d3 = max after a cyclic renaming; d1 <= d2 after the mirror (the mirror
// symmetry of the coefficients is checked exactly at the start).  Chart 1: x = (d1, d2, d3), d3 <= 1/2.  Chart 2: x = (d1, d2, w), w = 1 - s, d1 + d2 + w <= 1/2.
// Chart 3, for the triangles with L3 >= 2 cos(pi/16), where arccos(L3/2) is not smooth in d: x = (x1, x2, x3), A1 = pi/6 + (pi/2) x1, B3 = arccos(L3/2) = (pi/2) x2, A3 = (pi/2)(1 + x3),
// A2 = pi - A1 - A3, L1 = 2 sin A1 cos B3/sin A3, L2 = 2 sin A2 cos B3/sin A3; circumradius <= 1 says |x3| <= x2, and A1 >= alpha >= 30 deg, A1 <= A2 give 0 <= x1 <= 1/4.
// Boxes of charts 1 and 2 on which L3 >= 2 cos(pi/16) are left to chart 3.   Fourth variable: t = pi x4, 0 <= x4 <= 2.  F is a trigonometric polynomial in the position u of the midpoint of the third edge, with coefficients F_k(x).
//
// BOX TEST, in scaled variables y_i = (x_i - x0_i)/r_i in [-1, 1].  For each k: value, gradient and Hessian of F_k at the centre, and G3_i >= sum_{j,l} sup_box |d^3 F_k/dy_i dy_j dy_l|.
// (V) for all u: F - C ex <= f0 + sum_i phi(f_i, f_ii + sum_{j != i} |f_ij|) + (1/6) sum_i G3_i, f = F - C ex at the centre, phi(g, h) = max_{|y| <= 1} (g y + h y^2/2);
//     closed if this is <= 0 for all u.   (M) if d(F - C ex)/dy_i has one sign on the box for all u (i <= 3), the box is replaced by its worst face.
// For all u: values at the vertices of the triangular grid of step 1/m; on a triangle of that grid (circumradius 1/(m sqrt 3)) a function with second derivatives <= M in every
// direction differs from its linear interpolation by at most M/(6 m^2); phi and | | are convex, and Lipschitz with constants 1 and 1/2, so the vertex values plus these errors bound everything.
//
// ARITHMETIC.  Geometry and tables: class I (centre and radius in binary64, every operation widened), own sine and cosine.  The loops over k are plain doubles; every term they
// add is bounded by the matching term of the majorants (M0, G1, G2), every input is accurate to 2e-9 of its majorant for the values, 1e-8 for first and 1e-6 for second derivatives
// (checked), at most 8 inputs enter a term, so the errors are below REL0 = 1e-8 (values: 3 inputs), REL = 1e-7, REL2 = 1e-5 times the majorants.  No library sine or cosine is trusted; acos only as a guess that is checked.
//
// Usage: cert2 <coef file> <C numerator over 1024> <first slice> <last slice> <slices> <threads> [boxes per part]      or      cert2 <coef file> <C> selftest <seed> <boxes>
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
#include <omp.h>
#include <immintrin.h>
using namespace std;
#ifndef KM
#define KM 16
#endif

struct I { double m, r; };
static inline I mk(double m, double r) { return {m, r * (1 + 1e-14) + 3e-16 * fabs(m) + 1e-300}; }
static inline I pt(double m) { return {m, 0}; }
static inline I operator+(I a, I b) { return mk(a.m + b.m, a.r + b.r); }
static inline I operator-(I a, I b) { return mk(a.m - b.m, a.r + b.r); }
static inline I operator-(I a) { return {-a.m, a.r}; }
static inline I operator*(I a, I b) { return mk(a.m * b.m, fabs(a.m) * b.r + fabs(b.m) * a.r + a.r * b.r); }
static inline I operator*(double a, I b) { return mk(a * b.m, fabs(a) * b.r); }          // a exact
static inline I inv(I a) { double l = fabs(a.m) - a.r * (1 + 1e-15); if (!(l > 0)) { fprintf(stderr, "division by an interval with 0\n"); abort(); } double q = 1 / a.m; return mk(q, fabs(q) * a.r / (l * (1 - 1e-15))); }
static inline I operator/(I a, I b) { return a * inv(b); }
static inline double hi(I a) { return a.m + a.r + 3e-16 * (fabs(a.m) + a.r) + 1e-300; }
static inline double lo(I a) { return a.m - a.r - 3e-16 * (fabs(a.m) + a.r) - 1e-300; }
static inline double mag(I a) { return (fabs(a.m) + a.r) * (1 + 1e-15); }
static inline I hull(double a, double b) { return mk(.5 * (a + b), .5 * (b - a) + 2e-16 * (fabs(a) + fabs(b))); }
static inline I isqrt(I a) { double l = max(0.0, lo(a)), h = max(0.0, hi(a)); return hull(sqrt(l) * (1 - 3e-16), sqrt(h) * (1 + 3e-16)); }
static const I PI = {3.141592653589793, 1.3e-16}, S3 = {1.7320508075688772, 2.3e-16};
static const double UP = 1 + 1e-13;
static inline void ftz() { _mm_setcsr(_mm_getcsr() | 0x8040); }               // denormals to zero: an error below 1e-307, covered by the 1e-300 that mk adds

static void sincosI(I x, I& s, I& c) {                                       // Taylor to degree 21 / 20 on |y| <= .79 after reduction by pi/2, widened by the radius
    double n = nearbyint(x.m / 1.5707963267948966);
    if (!(fabs(n) < 1000)) { fprintf(stderr, "argument too large\n"); abort(); }
    I y = pt(x.m) - (.5 * n) * PI, z = y * y, a = pt(1), b = pt(1);
    for (int j = 10; j >= 1; j--) { a = pt(1) - z * a * inv(pt((2. * j) * (2 * j + 1))); b = pt(1) - z * b * inv(pt((2. * j) * (2 * j - 1))); }
    a = y * a; a.r += 1e-22 + x.r; b.r += 1e-22 + x.r;                        // remainders .8^23/23!, .8^22/22! < 1e-22
    int q = ((int)n % 4 + 4) % 4;
    if (q == 0) s = a, c = b; else if (q == 1) s = b, c = -a; else if (q == 2) s = -a, c = -b; else s = -b, c = a;
    if (s.r > 1) s = {0, 1}; if (c.r > 1) c = {0, 1};
}

// ---------------------------------------------------------------- one-dimensional tables: w_k(t) = kappa_k(t) sin(pi k.e(t)) and cos(pi k.e(t))
const int NT = 16384, LV = 15, JN = 6;
static int K, J, sym; static long den;
static int P_[KM], Q_[KM];
static double cf[KM][16][2];                                            // pole, al_0..al_J, be_1..be_J (re, im)
struct Jt { I c[JN]; };                                                  // f^(j)/j!
static Jt operator+(const Jt& a, const Jt& b) { Jt o; for (int i = 0; i < JN; i++) o.c[i] = a.c[i] + b.c[i]; return o; }
static Jt operator*(const Jt& a, const Jt& b) { Jt o; for (int n = 0; n < JN; n++) { I s = a.c[0] * b.c[n]; for (int j = 1; j <= n; j++) s = s + a.c[j] * b.c[n - j]; o.c[n] = s; } return o; }
static Jt scl(I f, const Jt& a) { Jt o; for (int i = 0; i < JN; i++) o.c[i] = f * a.c[i]; return o; }
static Jt dvd(const Jt& a, const Jt& b) { Jt o; I d = inv(b.c[0]); for (int n = 0; n < JN; n++) { I s = a.c[n]; for (int j = 1; j <= n; j++) s = s - b.c[j] * o.c[n - j]; o.c[n] = s * d; } return o; }
static void scj(const Jt& z, Jt& s, Jt& c) {
    sincosI(z.c[0], s.c[0], c.c[0]);
    for (int n = 1; n < JN; n++) { I a = pt(0), b = pt(0); for (int j = 1; j <= n; j++) { a = a + (double)j * (z.c[j] * c.c[n - j]); b = b + (double)j * (z.c[j] * s.c[n - j]); } s.c[n] = a * inv(pt(n)); c.c[n] = -(b * inv(pt(n))); }
}
static Jt cst(I v) { Jt o; for (int i = 0; i < JN; i++) o.c[i] = pt(0); o.c[0] = v; return o; }
static Jt lin(I v, double slope) { Jt o = cst(v); o.c[1] = pt(slope); return o; }

struct Node { alignas(64) double w[5][2][KM], c[5][KM], m5w[KM], m5c[KM]; };   // Taylor coefficients at the node, bounds of the fifth on the bin
struct Sup { alignas(64) double s[4][KM], c[4][KM]; };                         // sups of |w^(j)|, |cos^(j)|
static inline void supmax(const Sup& x, const Sup& y, Sup& o) {                 // entry by entry, row by row
    for (int d = 0; d < 4; d++) {
#pragma omp simd
        for (int k = 0; k < KM; k++) { o.s[d][k] = max(x.s[d][k], y.s[d][k]); o.c[d][k] = max(x.c[d][k], y.c[d][k]); }
    }
}
static vector<Node> TB; static vector<Sup> SP[LV];
static double infl[4] = {.01, .1, 1, 10}, REL0in = 0, RELin = 0, REL2in = 0;
static const double REL0 = 1e-8, REL = 1e-7, REL2 = 1e-5, HB = M_PI / NT * 1.002;         // half bin, a little enlarged

static void jets(int n, double rho, Jt wr[], Jt wi[], Jt cc[]) {               // at t = 2 pi n/NT + [-rho, rho]
    I t = (2.0 * n / NT) * PI; t.r += rho;
    Jt T = lin(t, 1), S, Co; scj(T, S, Co);
    int j0 = (int)floor(6.0 * n / NT + .5);                                    // nearest pole of cot 3t: t0 = 60 deg * j0
    I third = inv(pt(3)), t0 = double(j0) * (PI * third);
    double near = fabs(n * (2 * M_PI / NT) - j0 * M_PI / 3);
    vector<Jt> H, Hs; Jt one = cst(pt(1)); H.push_back(one);
    for (int j = 1; j <= J; j++) { Jt a, b; scj(lin((6.0 * j) * t, 6.0 * j), a, b); H.push_back(b); Hs.push_back(a); }
    Jt s3, c3, hs, hc, g1, g2, den5; scj(lin(3.0 * t, 3), s3, c3);
    bool ser = near < .05;                                                     // cot 3t sin(pi k.e(t)) near the pole: both factors through sin(delta/2)
    if (ser) {                                                                 // sin 3d = 2 sin(d/2) (cos(d/2) + cos(3d/2) + cos(5d/2)); e(t) - e(t0) = 2 sin(d/2) (-sin((t+t0)/2), cos((t+t0)/2))
        I d = (2.0 * n / NT) * PI - t0; d.r += rho; Jt D = lin(d, 1), a, c3h, c5;
        scj(scl(pt(.5), D), hs, hc); scj(scl(pt(1.5), D), a, c3h); scj(scl(pt(2.5), D), a, c5); den5 = hc + c3h + c5;
        Jt a3; scj(scl(pt(.5), lin(t + t0, 1)), g1, g2); scj(scl(pt(3), D), a3, c3);                      // cot 3t = cot 3 delta
    }
    for (int k = 0; k < K; k++) {
        I kx = pt(P_[k]), ky = pt(2 * Q_[k] - P_[k]) / S3;
        Jt z = scl(PI * kx, Co) + scl(PI * ky, S), sz, cz, pole; scj(z, sz, cz); cc[k] = cz;
        if (ser) {
            Jt g = scl(-kx, g1) + scl(ky, g2), ze = scl(2.0 * PI, hs * g), y = ze * ze, f = one;               // pi k.e(t) = pi k.e(t0) + ze
            for (int j = 17; j >= 1; j--) { f = scl(-inv(pt((2. * j) * (2 * j + 1))), y * f); f.c[0] = f.c[0] + pt(1); }   // sin(ze)/ze
            if (mag(ze.c[0]) > .8) { fprintf(stderr, "series range\n"); abort(); }
            for (int i = 0; i < JN; i++) f.c[i].r += 1e-18;                    // tail: |ze| <= .8 + 13 h at distance h; h = .1: 2.1^36/37! < 1e-31, over h^5 < 1e-26
            int a[6] = {P_[k], Q_[k], Q_[k] - P_[k], -P_[k], -Q_[k], P_[k] - Q_[k]}; double sg = (a[((j0 % 6) + 6) % 6] % 2) ? -1 : 1;
            pole = dvd(scl((3.0 * sg) * PI, c3 * f * g), den5);                 // 3 cot(3 delta) (-1)^{k.e(t0)} sin(ze)
        } else pole = scl(pt(3), dvd(c3 * sz, s3));
        Jt ar = cst(pt(0)), ai = ar; I dn = inv(pt((double)den));
        for (int j = 0; j <= J; j++) { ar = ar + scl(cf[k][1 + j][0] * dn, H[j]); ai = ai + scl(cf[k][1 + j][1] * dn, H[j]); }
        for (int j = 1; j <= J; j++) { ar = ar + scl(cf[k][1 + J + j][0] * dn, Hs[j - 1]); ai = ai + scl(cf[k][1 + J + j][1] * dn, Hs[j - 1]); }
        wr[k] = scl(cf[k][0][0] * dn, pole) + ar * sz; wi[k] = scl(cf[k][0][1] * dn, pole) + ai * sz;
    }
}
static double hyp(I a, I b) { double x = mag(a), y = mag(b); return sqrt(x * x + y * y) * (1 + 1e-15); }
static void tables() {
    TB.resize(NT); SP[0].resize(NT); double e0 = 0, e1 = 0, e2 = 0; const double fac[5] = {1, 1, 2, 6, 24};
#pragma omp parallel for schedule(static) reduction(max : e0, e1, e2)
    for (int n = 0; n < NT; n++) {
        vector<Jt> a(KM), b(KM), c(KM), A(KM), B(KM), C(KM); Node& T = TB[n]; Sup& S = SP[0][n]; memset(&T, 0, sizeof T); memset(&S, 0, sizeof S);
        jets(n, 0, a.data(), b.data(), c.data()); jets(n, HB, A.data(), B.data(), C.data());                    // at the node; on the whole bin
        for (int k = 0; k < K; k++) {
            double rw = 0, rc = 0;
            for (int i = 0; i < 5; i++) { T.w[i][0][k] = a[k].c[i].m; T.w[i][1][k] = b[k].c[i].m; T.c[i][k] = c[k].c[i].m; }
            T.m5w[k] = hyp(A[k].c[5], B[k].c[5]); T.m5c[k] = mag(C[k].c[5]);
            for (int j = 0; j < 4; j++) { S.s[j][k] = fac[j] * hyp(A[k].c[j], B[k].c[j]) * UP + infl[j]; S.c[j][k] = fac[j] * mag(C[k].c[j]) * UP + infl[j]; }
            // errors of w, w', w'' (and of the cosine) from the stored coefficients, the fifth-order remainder, rounding, and an error 1e-12 of the argument, relative to the sups
            for (int j = 0; j < 3; j++) {
                rw = rc = 0; double pw = 1;
                for (int i = j; i < 5; i++) { double f = fac[i] / fac[i - j]; rw += f * pw * (a[k].c[i].r + b[k].c[i].r); rc += f * pw * c[k].c[i].r; pw *= HB; }
                double f5 = j == 0 ? 1 : j == 1 ? 5 : 20; rw += f5 * T.m5w[k] * pw + 1e-12 * S.s[j + 1][k]; rc += f5 * T.m5c[k] * pw + 1e-12 * S.c[j + 1][k];
                double q = max(rw / S.s[j][k], rc / S.c[j][k]) * 1.01 + 1e-14; if (j == 0) e0 = max(e0, q); else if (j == 1) e1 = max(e1, q); else e2 = max(e2, q);
            }
        }
    }
    REL0in = e0; RELin = e1; REL2in = e2;
    for (int l = 1; l < LV; l++) {
        SP[l].resize(NT >> l);
        for (int n = 0; n < (NT >> l); n++) supmax(SP[l - 1][2 * n], SP[l - 1][2 * n + 1], SP[l][n]);
    }
}
struct Val { alignas(64) double w[3][2][KM], c[3][KM]; };                       // w, w', w'' and the cosine's at a point
static const double SC = NT / (2 * M_PI);
static bool look(I t, Val& v) {
    long n = lrint(t.m * SC); double d = (t - (2.0 * n / NT) * PI).m;
    if (!(fabs(d) < HB) || !(t.r < 5e-13)) return false;                         // error of d: below 1e-12 (radius of t, of 2 pi n/NT)
    const Node& T = TB[((n % NT) + NT) % NT];
#pragma omp simd
    for (int k = 0; k < KM; k++) {
        for (int z = 0; z < 2; z++) {
            const double a0 = T.w[0][z][k], a1 = T.w[1][z][k], a2 = T.w[2][z][k], a3 = T.w[3][z][k], a4 = T.w[4][z][k];
            v.w[0][z][k] = a0 + d * (a1 + d * (a2 + d * (a3 + d * a4))); v.w[1][z][k] = a1 + d * (2 * a2 + d * (3 * a3 + d * 4 * a4)); v.w[2][z][k] = 2 * a2 + d * (6 * a3 + d * 12 * a4);
        }
        const double a0 = T.c[0][k], a1 = T.c[1][k], a2 = T.c[2][k], a3 = T.c[3][k], a4 = T.c[4][k];
        v.c[0][k] = a0 + d * (a1 + d * (a2 + d * (a3 + d * a4))); v.c[1][k] = a1 + d * (2 * a2 + d * (3 * a3 + d * 4 * a4)); v.c[2][k] = 2 * a2 + d * (6 * a3 + d * 12 * a4);
    }
    return true;
}
static void sups(double a, double b, Sup& o) {                                  // sups over the arc [a, b]
    long i = (long)floor(a * SC - .5 - 1e-6), j = (long)ceil(b * SC + .5 + 1e-6); int l = 0;
    if (j - i >= NT / 2) { i = 0; j = 1; l = LV - 2; } else while (j - i > 1) { i >>= 1; j >>= 1; l++; }      // arithmetic shifts (floor)
    int n = NT >> l; supmax(SP[l][((i % n) + n) % n], SP[l][((j % n) + n) % n], o);
}

// ---------------------------------------------------------------- the grid of positions
const int M0G = 32, M1G = 64, NG = M1G * M1G;                                      // the coarse grid is every second vertex of the fine one
static double K2[KM];                                                             // (2 pi |k|)^2
static struct Grid { int m, n; double ge; vector<double> ec, es, vc, vs; } GR[2];  // cos, sin (2 pi (p i + q j)/m) by wave and by vertex; ge = 1/(6 m^2)
static void grid() {
    for (int l = 0; l < 2; l++) {
        Grid& g = GR[l]; g.m = l ? M1G : M0G; g.n = g.m * g.m; g.ge = 1.0 / (6.0 * g.n) * UP; g.ec.assign(KM * g.n, 0); g.es = g.ec; g.vc = g.ec; g.vs = g.ec;
        for (int k = 0; k < K; k++) for (int i = 0; i < g.m; i++) for (int j = 0; j < g.m; j++) {
            int a = ((P_[k] * i + Q_[k] * j) % g.m + g.m) % g.m, v = i * g.m + j; I s, c; sincosI((2.0 * a / g.m) * PI, s, c); g.ec[k * g.n + v] = g.vc[v * KM + k] = c.m; g.es[k * g.n + v] = g.vs[v * KM + k] = s.m;
        }
    }
    for (int k = 0; k < K; k++) K2[k] = 4 * M_PI * M_PI * (4.0 / 3) * (P_[k] * P_[k] - P_[k] * Q_[k] + Q_[k] * Q_[k]) * UP;
}

// ---------------------------------------------------------------- jets of the geometry on a box
struct GJ { I v, g[4], h[10]; double S0, S1[4], S2[4], S3[4]; };                 // scaled value, gradient, Hessian at the centre; S0 >= sup|f|, S1_i >= sup|f_i|, S2_i >= sum_j sup|f_ij|, S3_i >= sum_jl sup|f_ijl|
static const int ID[4][4] = {{0, 1, 2, 3}, {1, 4, 5, 6}, {2, 5, 7, 8}, {3, 6, 8, 9}};
static inline double sum4(const double* a) { return (a[0] + a[1] + a[2] + a[3]) * UP; }
static void tight(GJ& f) {
    for (int i = 0; i < 4; i++) { double s = f.S3[i]; for (int j = 0; j < 4; j++) s += mag(f.h[ID[i][j]]); f.S2[i] = min(f.S2[i] * UP, s * UP); f.S1[i] = min(f.S1[i] * UP, (mag(f.g[i]) + f.S2[i]) * UP); }
    f.S0 = min(f.S0 * UP, (mag(f.v) + sum4(f.S1)) * UP);
}
static GJ linear(I c0, const I c[4], const double* m, const double* r) {
    GJ f; f.v = c0; f.S0 = 0; for (int i = 0; i < 4; i++) { f.v = f.v + m[i] * c[i]; f.g[i] = r[i] * c[i]; f.S1[i] = mag(f.g[i]); f.S2[i] = f.S3[i] = 0; } for (int i = 0; i < 10; i++) f.h[i] = pt(0);
    f.S0 = (mag(f.v) + sum4(f.S1)) * UP; return f;
}
static GJ mul(const GJ& a, const GJ& b) {
    GJ o; o.v = a.v * b.v; for (int i = 0; i < 4; i++) o.g[i] = a.g[i] * b.v + a.v * b.g[i];
    for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) o.h[ID[i][j]] = a.h[ID[i][j]] * b.v + a.g[i] * b.g[j] + a.g[j] * b.g[i] + a.v * b.h[ID[i][j]];
    double a1 = sum4(a.S1), b1 = sum4(b.S1), a2 = sum4(a.S2), b2 = sum4(b.S2); o.S0 = a.S0 * b.S0;
    for (int i = 0; i < 4; i++) {
        o.S1[i] = a.S1[i] * b.S0 + a.S0 * b.S1[i]; o.S2[i] = a.S2[i] * b.S0 + a.S1[i] * b1 + a1 * b.S1[i] + a.S0 * b.S2[i];
        o.S3[i] = (a.S3[i] * b.S0 + 2 * a.S2[i] * b1 + a2 * b.S1[i] + a.S1[i] * b2 + 2 * a1 * b.S2[i] + a.S0 * b.S3[i]) * UP;
    }
    tight(o); return o;
}
static GJ comp(const GJ& f, I v, I d1, I d2, double P0, double P1, double P2, double P3) {      // phi(f): phi, phi', phi'' at the centre, sups of |phi^(j)| on the range
    GJ o; o.v = v; for (int i = 0; i < 4; i++) o.g[i] = d1 * f.g[i];
    for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) o.h[ID[i][j]] = d2 * (f.g[i] * f.g[j]) + d1 * f.h[ID[i][j]];
    double a = sum4(f.S1), a2 = sum4(f.S2); o.S0 = P0;
    for (int i = 0; i < 4; i++) { o.S1[i] = P1 * f.S1[i]; o.S2[i] = P2 * f.S1[i] * a + P1 * f.S2[i]; o.S3[i] = (P3 * f.S1[i] * a * a + P2 * (2 * f.S2[i] * a + f.S1[i] * a2) + P1 * f.S3[i]) * UP; }
    tight(o); return o;
}
static GJ comb(double a, const GJ& f, double b, const GJ& g) {                    // a f + b g, a and b exact
    GJ o; o.v = a * f.v + b * g.v; for (int i = 0; i < 4; i++) o.g[i] = a * f.g[i] + b * g.g[i]; for (int i = 0; i < 10; i++) o.h[i] = a * f.h[i] + b * g.h[i];
    double x = fabs(a), y = fabs(b); o.S0 = x * f.S0 + y * g.S0; for (int i = 0; i < 4; i++) o.S1[i] = x * f.S1[i] + y * g.S1[i], o.S2[i] = x * f.S2[i] + y * g.S2[i], o.S3[i] = (x * f.S3[i] + y * g.S3[i]) * UP;
    tight(o); return o;
}
static GJ gsin(const GJ& f) { I s, c; sincosI(f.v, s, c); return comp(f, s, c, -s, 1, 1, 1, 1); }
static GJ gcos(const GJ& f) { I s, c; sincosI(f.v, s, c); return comp(f, c, -s, -c, 1, 1, 1, 1); }
static bool good(const GJ& f, const double* r) {                                  // centre data accurate enough for REL
    if (!(f.v.r < 1e-12)) return false;
    // relative to the inflated majorants (inflate(): S1_i >= 1e-3 r_i, S2_i >= 1e-3 r_i sum r_j) this is 1e-8 for the gradient and 1e-6 for the Hessian
    for (int i = 0; i < 4; i++) { if (!(f.g[i].r <= 1e-11 * r[i] + 1e-280)) return false; for (int j = i; j < 4; j++) if (!(f.h[ID[i][j]].r <= 1e-9 * r[i] * r[j] + 1e-280)) return false; }
    return true;
}
static bool goodab(const GJ& f, const double* r) {        // sk291: ten times sharper than good()
    if (!(f.v.r < 1e-12)) return false;
    for (int i = 0; i < 4; i++) { if (!(f.g[i].r <= 1e-12 * r[i] + 1e-280)) return false; for (int j = i; j < 4; j++) if (!(f.h[ID[i][j]].r <= 1e-10 * r[i] * r[j] + 1e-280)) return false; }
    return true;
}
static void inflate(GJ& f, const double* r) { double R = r[0] + r[1] + r[2] + r[3]; for (int i = 0; i < 4; i++) f.S1[i] += 1e-3 * r[i], f.S2[i] += 1e-3 * r[i] * R; }

struct Box { double m[4], r[4]; unsigned char chart, cut; short hint; int depth; };  // centre and half width: dyadic, exact
struct Geo { GJ t[3], B[3], a[2], b[2], ex; double Bup3, minq; };                 // Bup3 >= arccos(L3/2) on the box

static bool geometry(const Box& b, Geo& G) {
    const double *m = b.m, *r = b.r; I hp = .5 * PI, p6 = PI * inv(pt(6)), z = pt(0), c[4];
    GJ L[3], A[3]; I zz[4] = {z, z, z, z}; int nb = 3; G.minq = 4; G.Bup3 = 9;
    if (b.chart == 3) {
        I c1[4] = {hp, z, z, z}, c2[4] = {-hp, z, -hp, z}, c3[4] = {z, z, hp, z}, cb[4] = {z, hp, z, z}; A[0] = linear(p6, c1, m, r); A[1] = linear(2.0 * p6, c2, m, r); A[2] = linear(hp, c3, m, r); G.B[2] = linear(z, cb, m, r);
        double dv = mag(A[2].v - hp) + sum4(A[2].S1); if (!(dv < .3)) return false; I s, co, sl, cl; sincosI(A[2].v, s, co); sincosI(pt(dv), sl, cl); I is = inv(s), i2 = is * is;
        double q = 1 / lo(cl) * UP, cc = hi(sl), q2 = q * q * UP;                       // sin A3 >= cos dv, |cos A3| <= sin dv
        GJ csc = comp(A[2], is, -(co * i2), (pt(1) + co * co) * (i2 * is), q, cc * q2, (1 + cc * cc) * q2 * q * UP, cc * (5 + cc * cc) * q2 * q2 * UP), R = mul(gcos(G.B[2]), csc);
        for (int j = 0; j < 2; j++) { GJ x = mul(gsin(A[j]), R); L[j] = comb(2, x, 0, x); }
        nb = 2;
    } else {
        GJ al; if (b.chart == 1) { c[0] = c[1] = c[2] = -p6; c[3] = z; al = linear(2.0 * p6, c, m, r); } else { c[0] = c[1] = c[3] = z; c[2] = p6; al = linear(p6, c, m, r); }
        double all = (lo(al.v) - sum4(al.S1)) * (1 - 1e-13); if (!(all > .42)) return false;
        I s, co; sincosI(al.v, s, co); I is = inv(s), ct = co * is, i2 = is * is; I sl, cl; sincosI(pt(all), sl, cl); double q = 1 / lo(sl) * UP, cc = hi(cl), q2 = q * q * UP;
        GJ cot = comp(al, ct, -i2, 2.0 * (ct * i2), hi(cl) * q * UP, q2, 2 * cc * q2 * q * UP, (2 + 4 * cc * cc) * q2 * q2 * UP);
        for (int j = 0; j < 3; j++) {
            I v[4]; for (int i = 0; i < 4; i++) v[i] = z; I v0 = z;                   // (pi/2) d_j as a linear function
            if (j < 2) v[j] = hp; else if (b.chart == 1) v[2] = hp; else { v0 = hp; v[0] = v[1] = v[2] = -hp; }
            GJ x = linear(v0, v, m, r); L[j] = comb(1, gcos(x), 1, mul(cot, gsin(x))); A[j] = comb(1, al, 1, x);
        }
    }
    I pz[4] = {z, z, z, PI}; GJ t1 = linear(z, pz, m, r), pi1 = linear(PI, zz, m, r);
    G.t[0] = t1; G.t[1] = comb(1, comb(1, t1, 1, pi1), -1, A[2]); G.t[2] = comb(1, comb(1, t1, 1, pi1), 1, A[1]);
    for (int j = 0; j < nb; j++) {
        double w = sum4(L[j].S1), Lh = (hi(L[j].v) + w) * UP, Ll = (lo(L[j].v) - w) * (1 - 1e-13); if (Ll < .8) return false;
        if (j == 2) { double u = acos(min(1.0, .5 * Ll)) + 1e-9; if (!(u >= 0 && u <= 3.1)) { fprintf(stderr, "acos out of range\n"); abort(); } I s2, c2; sincosI(pt(u), s2, c2); if (hi(c2) <= .5 * Ll) G.Bup3 = u; }
        double qh = 4 - Lh * Lh; G.minq = min(G.minq, qh); if (!(Lh < 2 && qh > .02)) { G.minq = 0; continue; }
        double g = acos(.5 * L[j].v.m); if (!(g >= 0 && g <= 1.5707963)) { fprintf(stderr, "acos out of range\n"); abort(); } I sg, cg; sincosI(pt(g), sg, cg); double res = mag(cg - .5 * L[j].v);
        I q4 = pt(4) - L[j].v * L[j].v, rt = isqrt(q4), ir = inv(rt), i3 = ir * ir * ir; double sm = min(lo(sg), .5 * lo(rt)); if (!(sm > 0)) return false;
        double h = 1 / (sqrt(qh) * (1 - 1e-13)), h2 = h * h;                              // |arccos a - arccos b| <= |a - b| / min sin on [0, pi/2]
        G.B[j] = comp(L[j], mk(g, res / sm * 1.0001), -ir, -(L[j].v * i3), 1.6, h, Lh * h2 * h * UP, (4 + 2 * Lh * Lh) * h2 * h2 * h * UP);
    }
    if (G.minq == 0) return true;                                                     // only Bup3 is meant to be used then
    I f = 2.0 * inv(S3), p3 = 2.0 * p6;
    for (int j = 0; j < 2; j++) {                                                 // edge vector j+1 = a e(0) + b e(60)
        GJ sx = gsin(G.t[j]), c3 = linear(p3, zz, m, r), sy = gsin(comb(1, c3, -1, G.t[j]));
        GJ x = mul(L[j], sy), y = mul(L[j], sx); G.a[j] = comp(x, f * x.v, f, z, mag(f) * x.S0, mag(f), 0, 0); G.b[j] = comp(y, f * y.v, f, z, mag(f) * y.S0, mag(f), 0, 0);
        if (!goodab(G.a[j], r) || !goodab(G.b[j], r)) return false;
    }
    G.ex = mul(mul(L[0], L[1]), gsin(A[2])); I q3 = -(.25 * S3); G.ex = comb(.5, G.ex, 1, linear(q3, zz, m, r));
    return true;
}

// ---------------------------------------------------------------- the test of a box
struct Stat { long boxes = 0, valid = 0, faces = 0, dropped = 0, raw = 0, corner = 0, fast = 0, fine = 0; int depth = 0; double why[24][8] = {{0}}; };
struct Work { alignas(64) double cr[15][KM], ci[15][KM], g[15][NG]; Val u, v; Sup su, sv; int gl[15]; };      // gl: the grid on which g[q] was computed
static double CC;                                                               // the constant C
static bool FULL = false; static double UBOUND; static int MONO[3];              // self-test: bound of F - C ex on the box, signs of the partials
#pragma omp threadprivate(UBOUND, MONO)
static inline double phi(double g, double h) { g = fabs(g); return h >= -g ? g + .5 * h : g * g / (-2 * h); }   // max over |y| <= 1 of g y + h y^2/2

static void vertex(const Work& w, int l, int q0, int q1, int n, double* o) {       // polynomials q0..q1-1 at the vertex n of the grid l
    const double *x = &GR[l].vc[n * KM], *y = &GR[l].vs[n * KM];
    for (int q = q0; q < q1; q++) { double s = 0; const double *a = w.cr[q], *b = w.ci[q];
#pragma omp simd reduction(+ : s)
        for (int k = 0; k < KM; k++) s += a[k] * x[k] - b[k] * y[k];
        o[q] = s; }
}
static void poly(Work& w, int l, int q) {
    if (w.gl[q] == l) return;
    w.gl[q] = l; const int N = GR[l].n; double* g = w.g[q]; for (int n = 0; n < N; n++) g[n] = 0;
    for (int k = 0; k < K; k++) { double a = w.cr[q][k], c = w.ci[q][k]; const double *x = &GR[l].ec[k * N], *y = &GR[l].es[k * N];
#pragma omp simd
        for (int n = 0; n < N; n++) g[n] += a * x[n] - c * y[n]; }
}

// returns 1 closed, 0 split (axis in ax), 2 reduced to a face (box changed)
static int run(Box& b, const Geo& G, Work& w, Stat& st, int& ax);
// returns 1 closed, 0 split (axis in ax), 2 reduced to a face (box changed)
static int test(Box& b, Work& w, Stat& st, int& ax) {
    if (b.chart < 3 && b.r[0] == 0 && b.r[1] == 0 && b.r[2] == 0 && b.m[0] == 0 && b.m[1] == 0 && b.m[2] == 0) { st.corner++; UBOUND = 0; return 1; }      // F = ex = 0 exactly
    static const double wt[4] = {1, 1, 1, 2}; const double* r = b.r;
    Geo G; ax = 0; for (int i = 1; i < 4; i++) if (r[i] * wt[i] > r[ax] * wt[ax]) ax = i;
    UBOUND = 1e9; MONO[0] = MONO[1] = MONO[2] = 0;
    if (!geometry(b, G)) return 0;
    if (b.chart < 3 && G.Bup3 <= .19634954) { st.raw++; return 1; }                     // < pi/16: all of the box lies in chart 3
    if (G.minq == 0) return 0;
    return run(b, G, w, st, ax);
}
static int run(Box& b, const Geo& G, Work& w, Stat& st, int& ax) {
    const double* r = b.r;
    memset(w.cr, 0, sizeof w.cr); memset(w.ci, 0, sizeof w.ci);
    int act[4], na = 0; for (int i = 0; i < 4; i++) if (r[i] > 0) act[na++] = i;
    double exl = CC * lo(G.ex.v) * (1 - 1e-14); if (exl < 0) exl = CC * lo(G.ex.v) * (1 + 1e-14);
    alignas(64) double pr[KM], pi_[KM], fp[KM], fq[KM], ap[KM], aq[KM], M0[KM], G1[4][KM], G2[4][KM], G3[4][KM], zsum[KM];
    for (int k = 0; k < KM; k++) { fp[k] = k < K ? P_[k] : 0; fq[k] = k < K ? Q_[k] : 0; ap[k] = fabs(fp[k]); aq[k] = fabs(fq[k]); zsum[k] = 0; }
    double SM = 0, SG1[4] = {0}, SG2[4] = {0}, SG3[4] = {0}; const double pi0 = 3.141592653589793, piu = 3.1415926535897936;
    for (int e = 0; e < 3; e++) {
        alignas(64) double th[4][KM], hh[10][KM], C1[4][KM], C2[4][KM], C3[4][KM]; memset(th, 0, sizeof th); memset(hh, 0, sizeof hh); memset(C1, 0, sizeof C1); memset(C2, 0, sizeof C2); memset(C3, 0, sizeof C3);
        for (int k = 0; k < KM; k++) pr[k] = 1, pi_[k] = 0;
        if (e < 2) {                                                             // phases: edge 1: -pi k.v2, edge 2: +pi k.v1, edge 3: 0
            int o = 1 - e; double sg = e == 0 ? -1 : 1; const GJ &a = G.a[o], &c = G.b[o]; I s1, c1, s2, c2; sincosI(sg * (PI * a.v), s1, c1); sincosI(sg * (PI * c.v), s2, c2);
            if (!(s1.r + c1.r + s2.r + c2.r < 1e-11)) return 0;
            double z1r[13], z1i[13], z2r[13], z2i[13]; z1r[6] = z2r[6] = 1; z1i[6] = z2i[6] = 0;
            for (int n = 1; n <= 6; n++) { z1r[6 + n] = z1r[5 + n] * c1.m - z1i[5 + n] * s1.m; z1i[6 + n] = z1r[5 + n] * s1.m + z1i[5 + n] * c1.m; z1r[6 - n] = z1r[6 + n]; z1i[6 - n] = -z1i[6 + n];
                z2r[6 + n] = z2r[5 + n] * c2.m - z2i[5 + n] * s2.m; z2i[6 + n] = z2r[5 + n] * s2.m + z2i[5 + n] * c2.m; z2r[6 - n] = z2r[6 + n]; z2i[6 - n] = -z2i[6 + n]; }
            for (int k = 0; k < K; k++) { double x = z1r[6 + P_[k]], y = z1i[6 + P_[k]], X = z2r[6 + Q_[k]], Y = z2i[6 + Q_[k]]; pr[k] = x * X - y * Y; pi_[k] = x * Y + y * X; }
            for (int i = 0; i < 4; i++) { double A = sg * pi0 * a.g[i].m, C = sg * pi0 * c.g[i].m;
#pragma omp simd
                for (int k = 0; k < KM; k++) th[i][k] = fp[k] * A + fq[k] * C; }
            for (int i = 0; i < 10; i++) { double A = sg * pi0 * a.h[i].m, C = sg * pi0 * c.h[i].m;
#pragma omp simd
                for (int k = 0; k < KM; k++) hh[i][k] = fp[k] * A + fq[k] * C; }
            double R = r[0] + r[1] + r[2] + r[3];
            for (int i = 0; i < 4; i++) { double A1 = piu * a.S1[i], B1 = piu * c.S1[i], A2 = piu * a.S2[i], B2 = piu * c.S2[i], A3 = piu * a.S3[i], B3 = piu * c.S3[i], i1 = 1e-3 * r[i], i2 = i1 * R;
#pragma omp simd
                for (int k = 0; k < KM; k++) {
                    C3[i][k] = (ap[k] * A3 + aq[k] * B3) * UP; double s = fabs(hh[ID[i][0]][k]) + fabs(hh[ID[i][1]][k]) + fabs(hh[ID[i][2]][k]) + fabs(hh[ID[i][3]][k]) + C3[i][k] + 1e-9 * i2;
                    double q = min((ap[k] * A2 + aq[k] * B2) * UP, s * UP); C2[i][k] = q + i2; C1[i][k] = min((ap[k] * A1 + aq[k] * B1) * UP, (fabs(th[i][k]) + q + 1e-9 * i1) * UP) + i1;
                } }
        }
        GJ tp = comb(1, G.t[e], 1, G.B[e]), tm = comb(1, G.t[e], -1, G.B[e]);
        if (!good(tp, r) || !good(tm, r)) return 0;
        inflate(tp, r); inflate(tm, r);
        if (!look(tp.v, w.u) || !look(tm.v, w.v)) return 0;
        double a = sum4(tp.S1), c = sum4(tm.S1), A2 = sum4(tp.S2), B2 = sum4(tm.S2);
        sups(tp.v.m - a - 1e-9, tp.v.m + a + 1e-9, w.su); sups(tm.v.m - c - 1e-9, tm.v.m + c + 1e-9, w.sv);
        const Val &U = w.u, &V = w.v; const Sup &S = w.su, &Z = w.sv;
        alignas(64) double W[2][KM], Dp[2][KM], Dm[2][KM], Epp[2][KM], Emm[2][KM], Epm[2][KM], gW[4][2][KM];
        for (int z = 0; z < 2; z++) {
#pragma omp simd
            for (int k = 0; k < KM; k++) {
                W[z][k] = U.w[0][z][k] * V.c[0][k] + V.w[0][z][k] * U.c[0][k];
                Dp[z][k] = U.w[1][z][k] * V.c[0][k] + V.w[0][z][k] * U.c[1][k]; Dm[z][k] = V.w[1][z][k] * U.c[0][k] + U.w[0][z][k] * V.c[1][k];
                Epp[z][k] = U.w[2][z][k] * V.c[0][k] + V.w[0][z][k] * U.c[2][k]; Emm[z][k] = V.w[2][z][k] * U.c[0][k] + U.w[0][z][k] * V.c[2][k]; Epm[z][k] = U.w[1][z][k] * V.c[1][k] + V.w[1][z][k] * U.c[1][k];
            }
            for (int ii = 0; ii < na; ii++) { int i = act[ii]; double p = tp.g[i].m, q = tm.g[i].m;
#pragma omp simd
                for (int k = 0; k < KM; k++) gW[i][z][k] = Dp[z][k] * p + Dm[z][k] * q; }
        }
#pragma omp simd
        for (int k = 0; k < KM; k++) { w.cr[0][k] += W[0][k] * pr[k] - W[1][k] * pi_[k]; w.ci[0][k] += W[0][k] * pi_[k] + W[1][k] * pr[k]; }
        for (int ii = 0; ii < na; ii++) { int i = act[ii]; const double* t = th[i];
#pragma omp simd
            for (int k = 0; k < KM; k++) { double x = gW[i][0][k] - W[1][k] * t[k], y = gW[i][1][k] + W[0][k] * t[k]; w.cr[1 + i][k] += x * pr[k] - y * pi_[k]; w.ci[1 + i][k] += x * pi_[k] + y * pr[k]; }
            for (int jj = ii; jj < na; jj++) { int j = act[jj], id = ID[i][j]; double pp = tp.g[i].m * tp.g[j].m, qq = tm.g[i].m * tm.g[j].m, pq = tp.g[i].m * tm.g[j].m + tp.g[j].m * tm.g[i].m, Ph = tp.h[id].m, Qh = tm.h[id].m; const double *s = th[j], *h = hh[id];
#pragma omp simd
                for (int k = 0; k < KM; k++) {
                    double Hr = Epp[0][k] * pp + Emm[0][k] * qq + Epm[0][k] * pq + Dp[0][k] * Ph + Dm[0][k] * Qh, Hi = Epp[1][k] * pp + Emm[1][k] * qq + Epm[1][k] * pq + Dp[1][k] * Ph + Dm[1][k] * Qh;
                    double x = Hr - gW[i][1][k] * s[k] - gW[j][1][k] * t[k] - W[1][k] * h[k] - W[0][k] * t[k] * s[k], y = Hi + gW[i][0][k] * s[k] + gW[j][0][k] * t[k] + W[0][k] * h[k] - W[1][k] * t[k] * s[k];
                    w.cr[5 + id][k] += x * pr[k] - y * pi_[k]; w.ci[5 + id][k] += x * pi_[k] + y * pr[k];
                } }
        }
        // majorants: m.. bound the partials of W in (t+, t-) on the box; W1, W2, W3 the row sums of its derivatives in y; then times e^{i theta}
        alignas(64) double mp[KM], mm[KM], mpp[KM], mmm[KM], mpm[KM], m3p[KM], m3m[KM], mppm[KM], mpmm[KM], W1[KM], W2[KM], E1[KM], E2[KM];
#pragma omp simd
        for (int k = 0; k < KM; k++) {
            double s0 = S.s[0][k], s1 = S.s[1][k], s2 = S.s[2][k], s3 = S.s[3][k], c1 = S.c[1][k], c2 = S.c[2][k], c3 = S.c[3][k], t0 = Z.s[0][k], t1 = Z.s[1][k], t2 = Z.s[2][k], t3 = Z.s[3][k], d1 = Z.c[1][k], d2 = Z.c[2][k], d3 = Z.c[3][k];
            M0[k] = (s0 + t0) * 1.02; mp[k] = s1 * 1.02 + t0 * c1; mm[k] = t1 * 1.02 + s0 * d1; mpp[k] = s2 * 1.02 + t0 * c2; mmm[k] = t2 * 1.02 + s0 * d2; mpm[k] = s1 * d1 + t1 * c1;                 // 1.02 >= the majorant 1 + .01 of |cos|
            m3p[k] = s3 + t0 * c3; m3m[k] = t3 + s0 * d3; mppm[k] = s2 * d1 + t1 * c2; mpmm[k] = s1 * d2 + t2 * c1;
            W1[k] = mp[k] * a + mm[k] * c; W2[k] = mpp[k] * a * a + mmm[k] * c * c + 2 * mpm[k] * a * c + mp[k] * A2 + mm[k] * B2;
            E1[k] = C1[0][k] + C1[1][k] + C1[2][k] + C1[3][k]; E2[k] = E1[k] * E1[k] + C2[0][k] + C2[1][k] + C2[2][k] + C2[3][k];
        }
        for (int k = 0; k < K; k++) SM += M0[k];
        for (int ii = 0; ii < na; ii++) { int i = act[ii]; double ai = tp.S1[i], ci = tm.S1[i], Ai = tp.S2[i], Bi = tm.S2[i], A3 = tp.S3[i], B3 = tm.S3[i];
#pragma omp simd
            for (int k = 0; k < KM; k++) {
                double w1 = mp[k] * ai + mm[k] * ci, w2 = mpp[k] * ai * a + mmm[k] * ci * c + mpm[k] * (ai * c + ci * a) + mp[k] * Ai + mm[k] * Bi;
                double w3 = m3p[k] * ai * a * a + m3m[k] * ci * c * c + mppm[k] * (2 * ai * a * c + ci * a * a) + mpmm[k] * (ai * c * c + 2 * ci * a * c) + mpp[k] * (2 * Ai * a + ai * A2) + mmm[k] * (2 * Bi * c + ci * B2)
                          + mpm[k] * (2 * Ai * c + ci * A2 + 2 * Bi * a + ai * B2) + mp[k] * A3 + mm[k] * B3;
                double e1 = C1[i][k], e2 = e1 * E1[k] + C2[i][k], e3 = e1 * E1[k] * E1[k] + 2 * C2[i][k] * E1[k] + e1 * (E2[k] - E1[k] * E1[k]) * UP + C3[i][k];
                G1[i][k] = w1 + M0[k] * e1; G2[i][k] = w2 + w1 * E1[k] + W1[k] * e1 + M0[k] * e2; G3[i][k] = w3 + 2 * w2 * E1[k] + W2[k] * e1 + w1 * E2[k] + 2 * W1[k] * e2 + M0[k] * e3;
            }
            for (int k = 0; k < K; k++) SG1[i] += G1[i][k], SG2[i] += G2[i][k], SG3[i] += G3[i][k];
        }
    }
    // norms: nn = sum |coefficient|, m2 = sum (2 pi |k|)^2 |coefficient|
    double nn[15] = {0}, m2[15] = {0};
    auto norm = [&](int q) { double s = 0, t = 0;
#pragma omp simd reduction(+ : s, t)
        for (int k = 0; k < KM; k++) { double a = sqrt(w.cr[q][k] * w.cr[q][k] + w.ci[q][k] * w.ci[q][k]); s += a; t += K2[k] * a; }
        nn[q] = s * UP; m2[q] = t * UP; };
    norm(0);
    double a1[4], a2[10], e1 = 0, e2 = 0; for (int i = 0; i < 4; i++) a1[i] = CC * G.ex.g[i].m; for (int i = 0; i < 10; i++) a2[i] = CC * G.ex.h[i].m;
    double Es = REL0 * SM, Gs = m2[0], N2 = 0, Em[4] = {0}, Gm[4] = {0}, NM[4] = {0}, E3 = 0;                 // Es, Em: errors not from the grid; Gs, Gm: sums of m2 (times ge)
    for (int ii = 0; ii < na; ii++) { int i = act[ii]; norm(1 + i); e1 += CC * G.ex.g[i].r + 1e-14 * fabs(a1[i]); Gs += m2[1 + i]; E3 += (SG3[i] + CC * G.ex.S3[i]) / 6; Es += REL * SG1[i] + .5 * REL2 * SG2[i];
        Gm[i] += m2[1 + i]; Em[i] += REL * SG1[i] + REL2 * SG2[i] + .5 * (SG3[i] + CC * G.ex.S3[i]) + CC * G.ex.g[i].r + 1e-14 * fabs(a1[i]); }
    for (int ii = 0; ii < na; ii++) for (int jj = ii; jj < na; jj++) { int i = act[ii], j = act[jj], id = ID[i][j]; norm(5 + id); double f = i == j ? .5 : 1, x = nn[5 + id] + fabs(a2[id]), y = CC * G.ex.h[id].r + 1e-14 * fabs(a2[id]), z = m2[5 + id];
        N2 += f * x; e2 += f * y; Gs += f * z; Em[i] += y; Gm[i] += z; NM[i] += x; if (i != j) Em[j] += y, Gm[j] += z, NM[j] += x; }
    Es += e1 + e2 + E3 + 1e-14 * (nn[0] + fabs(exl)); double EV[2], EM[2][4]; for (int l = 0; l < 2; l++) { EV[l] = (Es + Gs * GR[l].ge) * UP; for (int i = 0; i < 4; i++) EM[l][i] = (Em[i] + Gm[i] * GR[l].ge) * UP; }
    for (int i = 0; i < 4; i++) NM[i] *= UP;
    double V[15], h[10], row[4], w0val = 0; for (int q = 0; q < 15; q++) w.gl[q] = -1;
    auto local = [&](int l, int n) {                                                // the bound of (V) at the vertex n of the grid l, without EV
        vertex(w, l, 0, 15, n, V); for (int i = 0; i < 10; i++) h[i] = V[5 + i] - a2[i];
        w0val = V[0]; double T = V[0] - exl; for (int ii = 0; ii < na; ii++) { int i = act[ii]; double c = 0; for (int jj = 0; jj < na; jj++) if (act[jj] != i) c += fabs(h[ID[i][act[jj]]]); row[i] = c + fabs(h[ID[i][i]]); T += phi(V[1 + i] - a1[i], h[ID[i][i]] + c); }
        return T; };
    // (V) on the whole grid l: is the bound + EV <= 0 at every vertex?  wmax, wn: the worst vertex met
    auto whole = [&](int l, double& wmax, int& wn, bool slow) {
        const int N = GR[l].n; poly(w, l, 0); for (int ii = 0; ii < na; ii++) poly(w, l, 1 + act[ii]);
        static thread_local double base[NG], tot[NG], dg[4][NG]; for (int n = 0; n < N; n++) base[n] = w.g[0][n];
        for (int ii = 0; ii < na; ii++) { int i = act[ii]; const double* g = w.g[1 + i]; double c = a1[i];
#pragma omp simd
            for (int n = 0; n < N; n++) base[n] += fabs(g[n] - c); }
        double mx = -1e9; wn = 0; for (int n = 0; n < N; n++) if (base[n] > mx) mx = base[n], wn = n;
        if (mx + N2 + EV[l] <= exl && !FULL) { st.fast++; wmax = mx + N2 - exl; return true; }
        double t = local(l, wn); wmax = t; int nm = wn; if (t + EV[l] > 0 && !FULL) return false;
        int nf = 0; for (int n = 0; n < N; n++) nf += base[n] + N2 + EV[l] > exl;
        if (FULL ? !slow : nf > 64) {                                              // many vertices: all second derivatives on the whole grid
            memcpy(tot, w.g[0], sizeof(double) * N);
            for (int ii = 0; ii < na; ii++) for (int jj = ii; jj < na; jj++) poly(w, l, 5 + ID[act[ii]][act[jj]]);
            for (int ii = 0; ii < na; ii++) { int i = act[ii]; double* q = dg[i]; const double* z = w.g[5 + ID[i][i]]; double c = a2[ID[i][i]]; for (int n = 0; n < N; n++) q[n] = z[n] - c;
                for (int jj = 0; jj < na; jj++) if (act[jj] != i) { const double* y = w.g[5 + ID[i][act[jj]]]; double c1 = a2[ID[i][act[jj]]];
#pragma omp simd
                    for (int n = 0; n < N; n++) q[n] += fabs(y[n] - c1); }
                const double* g = w.g[1 + i]; double c2 = a1[i];
#pragma omp simd
                for (int n = 0; n < N; n++) { double x = fabs(g[n] - c2), y = q[n]; tot[n] += y >= -x ? x + .5 * y : x * x / (-2 * y); } }
            wmax = -1e9; for (int n = 0; n < N; n++) if (tot[n] > wmax) wmax = tot[n], wn = n;
            wmax -= exl; return wmax + EV[l] <= 0;
        }
        for (int n = 0; n < N; n++) if (n != nm && (FULL || base[n] + N2 + EV[l] > exl)) { t = local(l, n); if (t > wmax) wmax = t, wn = n; if (t + EV[l] > 0 && !FULL) return false; }
        return wmax + EV[l] <= 0; };
    int hint = b.hint; double T = local(1, hint);                                    // hint: a vertex of the fine grid
    for (int l = 0; l < 2; l++) {
        if (T + EV[l] > 0 && !FULL) continue;
        double wm; int wv; bool ok = whole(l, wm, wv, b.depth & 2); if (FULL) UBOUND = min(UBOUND, wm + EV[l]);
        if (ok && !FULL) { st.valid++; st.fine += l; return 1; }
        hint = l ? wv : (wv / M0G) * 2 * M1G + (wv % M0G) * 2; T = wm; if (!FULL && T + EV[1] > 0) break;
    }
    T = local(1, hint);
    // (M) monotone faces: signs at the hint vertex first
    bool red = false; double keep[4], krow[4]; for (int i = 0; i < 4; i++) keep[i] = V[1 + i] - a1[i], krow[i] = r[i] > 0 ? row[i] : 0;
    for (int i = 0; i < 3; i++) for (int l = 0; l < 2; l++) {
        if (r[i] == 0 || fabs(keep[i]) <= krow[i] + EM[1][i]) break;
        const double s = keep[i] > 0 ? 1 : -1, e = EM[l][i]; const int N = GR[l].n; int bad = nn[1 + i] + NM[i] + e <= fabs(a1[i]) && s * a1[i] < 0 ? 0 : -1;       // bad: 0 one sign, 1 not, 2 stopped by the grid error only
        if (bad) {
            poly(w, l, 1 + i); const double* g = w.g[1 + i]; bad = 0;
            for (int n = 0; n < N && bad != 1; n++) { double x = s * (g[n] - a1[i]); if (x >= NM[i] + e) continue;
                vertex(w, l, 5, 15, n, V); double c = 0; for (int jj = 0; jj < na; jj++) c += fabs(V[5 + ID[i][act[jj]]] - a2[ID[i][act[jj]]]); if (x < c + e) bad = x < c + EM[1][i] ? 1 : 2; if (bad == 2 && l == 0) break; }
        }
        if (bad == 0) { MONO[i] = (int)s; if (!FULL) { b.m[i] += s * r[i]; b.r[i] = 0; b.cut = 0; red = true; st.faces++; } }
        if (bad != 2) break;
    }
    b.hint = (short)hint;
    if (red) return 2;
    { double* y = st.why[min(23, max(0, (int)(-2 * log2(max(1e-9, G.ex.v.m)))))]; double x0 = exl - w0val, ph = T + x0; y[0]++; y[1] += x0; y[2] += ph; y[3] += Gs * GR[0].ge; y[4] += E3; y[5] += Es - E3; y[6] += r[3]; y[7] += max(r[0], max(r[1], r[2])); }
    double bs = -1; for (int ii = 0; ii < na; ii++) { int i = act[ii]; double s = krow[i] + .5 * (SG3[i] + CC * G.ex.S3[i]) + .05 * fabs(keep[i]); if (s > bs) bs = s, ax = i; }
    return 0;
}

static bool empty(const Box& b) {                                                 // no point of the sorted simplex in the box (exact: dyadic numbers)
    if (!b.cut) return false;
    double l0 = b.m[0] - b.r[0], l1 = b.m[1] - b.r[1], l2 = b.m[2] - b.r[2], h1 = b.m[1] + b.r[1], h2 = b.m[2] + b.r[2];
    if (b.chart == 3) return max(0.0, fabs(b.m[2]) - b.r[2]) > b.m[1] + b.r[1];
    if (l0 > h1) return true;
    return b.chart == 1 ? (l1 > h2 || l0 + l1 + l2 > 1) : l0 + l1 + l2 > .5;
}

// ---------------------------------------------------------------- self-test: direct values from the definition, against the enclosures
typedef long double LD; typedef complex<long double> CD;
static LD direct(LD d1, LD d2, LD d3, LD t, LD u1, LD u2, LD* ex) {                   // F(T) - C ex(T); third edge's midpoint at u1 e(0) + u2 e(60)
    const LD pi = acosl(-1.0L), s3 = sqrtl(3.0L); LD al = (pi - pi / 2 * (d1 + d2 + d3)) / 3, A2 = al + pi / 2 * d2, A3 = al + pi / 2 * d3, l1 = sinl(al + pi / 2 * d1) / sinl(al), l2 = sinl(A2) / sinl(al);
    LD x[3], y[3]; x[0] = y[0] = 0; x[1] = l1 * cosl(t); y[1] = l1 * sinl(t); x[2] = x[1] + l2 * cosl(t + pi - A3); y[2] = y[1] + l2 * sinl(t + pi - A3);
    LD sx = u1 + u2 / 2 - (x[0] + x[2]) / 2, sy = u2 * s3 / 2 - (y[0] + y[2]) / 2, F = 0;
    for (int e = 0; e < 3; e++) {
        LD vx = x[(e + 1) % 3] - x[e], vy = y[(e + 1) % 3] - y[e], mx = (x[(e + 1) % 3] + x[e]) / 2 + sx, my = (y[(e + 1) % 3] + y[e]) / 2 + sy, L = hypotl(vx, vy), a = atan2l(vy, vx), B = acosl(min(1.0L, L / 2));
        for (int k = 0; k < K; k++) {
            LD kx = P_[k], ky = (2 * Q_[k] - P_[k]) / s3; CD w[2]; LD c[2];
            for (int z = 0; z < 2; z++) { LD s = z ? a - B : a + B; CD ka = CD(cf[k][0][0], cf[k][0][1]) * (3 * cosl(3 * s) / sinl(3 * s)); for (int j = 0; j <= J; j++) ka += CD(cf[k][1 + j][0], cf[k][1 + j][1]) * cosl(6 * j * s); for (int j = 1; j <= J; j++) ka += CD(cf[k][1 + J + j][0], cf[k][1 + J + j][1]) * sinl(6 * j * s);
                LD q = pi * (kx * cosl(s) + ky * sinl(s)); w[z] = ka / (LD)den * sinl(q); c[z] = cosl(q); }
            CD W = w[0] * c[1] + w[1] * c[0]; LD ph = 2 * pi * (kx * mx + ky * my); F += (W * CD(cosl(ph), sinl(ph))).real();
        }
    }
    LD area = ((x[1] - x[0]) * (y[2] - y[0]) - (x[2] - x[0]) * (y[1] - y[0])) / 2; *ex = area - s3 / 4; return F - CC * *ex;
}
static void shape(int chart, const double* x, double* d) {                              // chart coordinates to (d1, d2, d3)
    d[0] = x[0]; d[1] = x[1]; d[2] = chart == 1 ? x[2] : 1 - x[0] - x[1] - x[2];
    if (chart == 3) { const double q = M_PI / 2; double A1 = M_PI / 6 + q * x[0], A3 = q * (1 + x[2]), al = asin(sin(A3) / (2 * cos(q * x[1]))); d[0] = (A1 - al) / q; d[1] = (M_PI - A1 - A3 - al) / q; d[2] = (A3 - al) / q; }
}
static int selftest(unsigned seed, int N) {
    FULL = true; long bad = 0, used = 0, mono = 0, mbad = 0; double worst = -1e9, gapmax = 0, gapsum = 0;
#pragma omp parallel reduction(+ : bad, used, mono, mbad, gapsum) reduction(max : worst, gapmax)
    {
        ftz(); mt19937_64 g(seed + 1000 * omp_get_thread_num()); auto U = [&](double a, double b) { return a + (b - a) * (g() >> 11) * 0x1p-53; };
        Work* w = (Work*)aligned_alloc(64, (sizeof(Work) + 63) / 64 * 64); Stat st;
#pragma omp for schedule(dynamic, 16)
        for (int n = 0; n < N; n++) {
            Box b; b.chart = 1 + (g() & 1); b.cut = 0; b.hint = 0; b.depth = g() & 3; b.hint = g() % NG; double sz = pow(2, U(-9, -3));
            for (int i = 0; i < 4; i++) { b.r[i] = (g() % 5 == 0 && i < 3) ? 0 : ldexp(1, (int)floor(log2(sz * U(.3, 1)))); b.m[i] = i == 3 ? U(0, 2) : (g() % 3 == 0 ? b.r[i] : U(0, .33)); }
            if (g() % 3 == 0) { b.chart = 3; b.m[0] = U(0, .25); b.m[1] = g() % 3 ? U(0, .125) : b.r[1]; b.m[2] = U(-.125, .125); }
            else if (g() % 4 == 0) { b.chart = 2; b.m[2] = g() % 2 ? b.r[2] : U(0, .05); b.m[0] = U(0, .33); b.m[1] = max(0.0, .3333 - b.m[0] + U(-.1, .1)); }     // near the triangles with a side 2
            int ax; Box b1 = b; test(b1, *w, st, ax); double ub = UBOUND; int mo[3] = {MONO[0], MONO[1], MONO[2]}; if (ub > 1e8) continue; used++;
            double best = -1e9;
            for (int q = 0; q < 400; q++) {
                double y[4]; for (int i = 0; i < 4; i++) y[i] = q % 4 == 0 ? (g() & 1 ? 1 : -1) : U(-1, 1); double x[4]; for (int i = 0; i < 4; i++) x[i] = b.m[i] + y[i] * b.r[i];
                double X[3]; shape(b.chart, x, X); if (X[0] + X[1] + X[2] > 1) continue; LD ex; double u1 = U(0, 1), u2 = U(0, 1);
                double f = direct(X[0], X[1], X[2], M_PI * (LD)x[3], u1, u2, &ex); if (isnan(f)) continue; best = max(best, f);
                if (f > ub + 1e-12) bad++;
                for (int i = 0; i < 3; i++) if (mo[i] && b.r[i] > 0) { double e = 1e-5; double z[4] = {x[0], x[1], x[2], x[3]}; z[i] += e; double Z[3]; shape(b.chart, z, Z); LD e2; double f2 = direct(Z[0], Z[1], Z[2], M_PI * (LD)z[3], u1, u2, &e2); mono++; if (mo[i] * (f2 - f) < -1e-8) mbad++; }
            }
            worst = max(worst, best - ub); if (best > -1e8) { gapsum += ub - best; gapmax = max(gapmax, ub - best); }
        }
        free(w);
    }
    // the mirror: F(T) = F(mirror image of T) at random triangles
    mt19937_64 g(seed); auto U = [&](double a, double b) { return a + (b - a) * (g() >> 11) * 0x1p-53; }; double mir = 0;
    for (int n = 0; n < 2000; n++) {                                                 // the mirror image has d1, d2 exchanged and its first edge the image of the first edge reversed
        double d1 = U(0, .3), d2 = U(0, .3), d3 = U(0, .4), t = U(0, 6.28), u1 = U(0, 1), u2 = U(0, 1); LD e1, e2; const LD pi = acosl(-1.0L), s3 = sqrtl(3.0L);
        // T: vertices V1, V2, V3, edge 1 from V1 to V2 (length L1), third edge V3 V1.  Image: counterclockwise order V2', V1', V3'; its first edge V2'V1' has length L1, its second V1'V3' length L3, its third V3'V2' length L2
        LD al = (pi - pi / 2 * (d1 + d2 + d3)) / 3, l1 = sinl(al + pi / 2 * d1) / sinl(al), l2 = sinl(al + pi / 2 * d2) / sinl(al), A3 = al + pi / 2 * d3, x[3], y[3];
        x[0] = y[0] = 0; x[1] = l1 * cosl(t); y[1] = l1 * sinl(t); x[2] = x[1] + l2 * cosl(t + pi - A3); y[2] = y[1] + l2 * sinl(t + pi - A3);
        LD sx = u1 + u2 / 2.0L - (x[0] + x[2]) / 2, sy = u2 * s3 / 2 - (y[0] + y[2]) / 2; for (int i = 0; i < 3; i++) x[i] += sx, y[i] += sy;
        for (int i = 0; i < 3; i++) if (sym == 90) x[i] = -x[i]; else y[i] = -y[i];
        LD t2 = atan2l(y[0] - y[1], x[0] - x[1]), mx = (x[2] + x[1]) / 2, my = (y[2] + y[1]) / 2, v2 = my * 2 / s3, v1 = mx - v2 / 2;
        double f1 = direct(d1, d2, d3, t, u1, u2, &e1), f2 = direct(d1, d3, d2, t2, v1, v2, &e2); mir = max(mir, fabs(f1 - f2));
    }
    printf("self-test: %ld boxes with a bound, samples above it %ld, largest (sample - bound) %.3e, mean gap %.4f, max gap %.3f; monotone checks %ld, wrong sign %ld; mirror defect %.2e\n", used, bad, worst, gapsum / max(1L, used), gapmax, mono, mbad, mir);
    return bad || mbad || mir > 1e-9;
}

int main(int argc, char** argv) {
    if (argc < 6) { printf("usage\n"); return 2; }
    FILE* f = fopen(argv[1], "r"); if (!f || fscanf(f, "%d %d %ld %d", &K, &J, &den, &sym) != 4 || K > KM || J > 6) { printf("bad file\n"); return 2; }
    for (int k = 0; k < K; k++) { if (fscanf(f, "%d %d", &P_[k], &Q_[k]) != 2) return 2; for (int j = 0; j < 2 + 2 * J; j++) { long a, b; if (fscanf(f, "%ld %ld", &a, &b) != 2) return 2; cf[k][j][0] = a; cf[k][j][1] = b; }
        if (abs(P_[k]) > 6 || abs(Q_[k]) > 6) return 2; }
    fclose(f);
    // mirror symmetry, exact: k = (p, q) -> (p, p - q) (y -> -y; x -> -x is minus that); kappa_{sk}(-t) = -kappa_k(t); kappa_{-k} = -conj kappa_k
    for (int k = 0; k < K; k++) {
        int p = P_[k], q = P_[k] - Q_[k], hit = 0; if (sym == 90) p = -p, q = -q;
        for (int l = 0; l < K; l++) for (int s = 1; s >= -1; s -= 2) if (P_[l] == s * p && Q_[l] == s * q) {
            hit = 1; for (int j = 0; j < 2 + 2 * J; j++) { double re = cf[l][j][0], im = cf[l][j][1]; if (s < 0) re = -re; bool cosine = j >= 1 && j <= 1 + J; double g = cosine ? -1 : 1;
                if (re != g * cf[k][j][0] || im != g * cf[k][j][1]) hit = 0; }
        }
        if (!hit) { printf("no mirror symmetry at mode %d %d\n", P_[k], Q_[k]); return 2; }
    }
    for (int k = K; k < KM; k++) P_[k] = Q_[k] = 0;
    double num = atof(argv[2]); CC = num / 1024; bool self = !strcmp(argv[3], "selftest");
    tables(); grid(); printf("%s: modes %d, J %d, grids %d and %d, C = %.0f/1024, relative errors of the tables %.1e %.1e %.1e (value, first, second derivative)\n", argv[1], K, J, M0G, M1G, num, REL0in, RELin, REL2in); fflush(stdout);
    if (REL0in > 2e-9 || RELin > 1e-8 || REL2in > 1e-6) { printf("table too rough\n"); return 2; }
    if (self) return selftest(atoi(argv[4]), atoi(argv[5]));
    if (!strcmp(argv[3], "box")) {                                                // one box: cert2 <file> <C> box chart m0 m1 m2 m3 r0 r1 r2 r3
        Box b; b.chart = atoi(argv[4]); b.cut = 0; b.hint = 0; b.depth = 0; for (int i = 0; i < 4; i++) b.m[i] = atof(argv[5 + i]), b.r[i] = atof(argv[9 + i]);
        Geo G; bool g = geometry(b, G); printf("geometry %d minq %.4f Bup3 %.6f\n", g, G.minq, G.Bup3);
        for (int j = 0; j < 2; j++) printf("a%d: v.r %.1e g.r/r %.1e %.1e h0.r/r2 %.1e good %d %d\n", j, G.a[j].v.r, G.a[j].g[0].r / b.r[0], G.a[j].g[3].r / b.r[3], G.a[j].h[0].r / b.r[0] / b.r[0], good(G.a[j], b.r), good(G.b[j], b.r));
        for (int j = 0; j < 3; j++) { GJ tp = comb(1, G.t[j], 1, G.B[j]); printf("t+%d: v %.6f r %.1e good %d S1 %.2e S3 %.2e\n", j, tp.v.m, tp.v.r, good(tp, b.r), sum4(tp.S1), sum4(tp.S3)); }
        Work* w = (Work*)aligned_alloc(64, (sizeof(Work) + 63) / 64 * 64); Stat st; int ax; FULL = true; Box c = b; int q = test(c, *w, st, ax); printf("test %d axis %d bound %.6f ex %.6f hint %d mono %d %d %d\n", q, ax, UBOUND, G.ex.v.m, c.hint, MONO[0], MONO[1], MONO[2]); return 0;
    }
    int s0 = atoi(argv[3]), s1 = atoi(argv[4]), ns = atoi(argv[5]); if (argc > 6) omp_set_num_threads(atoi(argv[6])); long cap = argc > 7 ? atol(argv[7]) : 2000000000L;
    if (ns & (ns - 1)) { printf("slices must be a power of 2\n"); return 2; }
    Stat T; bool fail = false; double tt = omp_get_wtime(); int done = 0; long total = 0; int parts = (s1 - s0) * 20;
#pragma omp parallel
    {
        ftz(); Work* w = (Work*)aligned_alloc(64, (sizeof(Work) + 63) / 64 * 64); Stat st; vector<Box> S;
#pragma omp for schedule(dynamic, 1)
        for (int j = 0; j < parts; j++) {
            if (fail) continue;
            Box b; int c = j % 20; b.chart = c < 8 ? 1 : c < 16 ? 2 : 3; b.cut = 1; b.hint = 0; b.depth = 0; for (int i = 0; i < 3; i++) b.r[i] = .125, b.m[i] = ((c >> i) & 1) ? .375 : .125; b.r[3] = 1.0 / ns; b.m[3] = (2.0 * (s0 + j / 20) + 1) / ns;
            if (c >= 16) { b.r[0] = b.r[1] = b.r[2] = .0625; b.m[0] = (c & 1) ? .1875 : .0625; b.m[1] = .0625; b.m[2] = (c & 2) ? .0625 : -.0625; }
            S.assign(1, b); long mine = 0;
            while (!S.empty()) {
                b = S.back(); S.pop_back(); st.boxes++; mine++;
                if (empty(b)) { st.dropped++; continue; }
                int ax, q; while ((q = test(b, *w, st, ax)) == 2) st.boxes++, mine++;
                if (q == 1) continue;
                if (b.r[ax] == 0) { ax = 3; for (int i = 0; i < 4; i++) if (b.r[i] > b.r[ax]) ax = i; }
                if (++b.depth > 100 || b.r[ax] < 1e-10 || mine > cap) {
#pragma omp critical
                    { if (!fail) printf("OPEN: chart %d centre %.6f %.6f %.6f t %.6f (deg %.3f) half widths %.1e %.1e %.1e %.1e depth %d, boxes in this part %ld\n", b.chart, b.m[0], b.m[1], b.m[2], b.m[3], 180 * b.m[3], b.r[0], b.r[1], b.r[2], b.r[3], b.depth, mine); fail = true; }
                    break;
                }
                st.depth = max(st.depth, b.depth); b.r[ax] *= .5; Box a = b; a.m[ax] -= a.r[ax]; b.m[ax] += b.r[ax]; S.push_back(a); S.push_back(b);
            }
#pragma omp critical
            { done++; total += mine; if (done % max(1, parts / 16) == 0) { printf("parts %d/%d boxes %ld, %.0f s\n", done, parts, total, omp_get_wtime() - tt); fflush(stdout); } }
        }
#pragma omp critical
        { T.boxes += st.boxes; T.valid += st.valid; T.faces += st.faces; T.dropped += st.dropped; T.raw += st.raw; T.corner += st.corner; T.fast += st.fast; T.fine += st.fine; for (int i = 0; i < 24; i++) for (int q = 0; q < 8; q++) T.why[i][q] += st.why[i][q]; T.depth = max(T.depth, st.depth); }
        free(w);
    }
    printf("boxes %ld valid %ld (by norms %ld, on the fine grid %ld) faces %ld dropped %ld left to chart 3 %ld corners %ld depth %d, %.0f s\n", T.boxes, T.valid, T.fast, T.fine, T.faces, T.dropped, T.raw, T.corner, T.depth, omp_get_wtime() - tt);
    printf("split boxes by size of ex: ex >= 2^-(n+1)/2, count, means: slack C ex - F at the worst vertex, first and second order, grid error, third order, rounding, half width of t, of the shape\n");
    for (int i = 0; i < 24; i++) if (T.why[i][0] > 0) { double n = T.why[i][0]; printf("  %2d %9.0f  %.2e  %.2e  %.2e  %.2e  %.2e  %.2e  %.2e\n", i, n, T.why[i][1] / n, T.why[i][2] / n, T.why[i][3] / n, T.why[i][4] / n, T.why[i][5] / n, T.why[i][6] / n, T.why[i][7] / n); }
    printf(fail ? "NOT CLOSED\n" : "CLOSED: F <= %.0f/1024 ex on every admissible triangle, slices [%d, %d) of %d\n", num, s0, s1, ns);
    return fail ? 1 : 0;
}
