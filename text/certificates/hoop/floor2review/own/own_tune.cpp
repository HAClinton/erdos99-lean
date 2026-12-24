// Referee sk274's own certifier for condition (C) of FLOOR:MW.  Written before reading cert2.cpp / certB.cpp.
//
// Claim tested: F(T) <= C * ex(T) for every triangle with sides >= 1 and circumradius <= 1, every turn, every position.
//
// Parametrisation (not the push's): the half angles B_i = arccos(L_i/2) of the three sides, in ONE linear polytope:
//   0 <= B_i <= 60 deg, B_1+B_2+B_3 >= 90 deg, B_1+B_2-B_3 <= 90 deg, B_3 the smallest (edge 3 the longest side);
//   chart E: y_i = 60-B_i, used for B_3 >= 45;  chart O: y_1 = 60-B_1, y_2 = 60-B_2, y_3 = B_3-(B_1+B_2-90), for B_3 <= 45.
//   Fourth variable: the direction tau of edge 3, over the full circle.
// Position: no fixed grid.  F(., c) is a trigonometric polynomial in the centroid c with explicit coefficients G_k; its sup
//   is bounded by branch and bound on the cell of the position torus with Bernstein-type bounds from the |G_k|.
// Arithmetic: balls (centre, radius) in double, vectorised over the waves.  The functions w_k(t), cos(pi k.e(t)) come from
//   their Fourier series (|n| <= 100, quad precision), so the poles of cot 3t never appear.
//
// build: g++ -O3 -march=native -ffp-contract=off -fopenmp -DNL=16 own.cpp -o own16 -lquadmath      (NL=32 for 21 waves)
// run:   ./own16 COEF num den cores [test N | maxboxes N]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <atomic>
#include <algorithm>
#include <random>
#include <omp.h>
#include <quadmath.h>
#ifndef NL
#define NL 16
#endif
using namespace std;
typedef double V __attribute__((vector_size(NL * 8)));
typedef long long VI __attribute__((vector_size(NL * 8)));
typedef __float128 Q;

static const double EPS = 1.2e-16, INF = 1 + 1e-15, TINY = 1e-300;
static inline double ab(double x) { return fabs(x); }
static inline V ab(const V &x) { return (V)((VI)x & 0x7fffffffffffffffLL); }
template <class T> struct Bl { T c, r; };
typedef Bl<double> B;
typedef Bl<V> VB;
template <class T> static inline Bl<T> operator+(const Bl<T> &a, const Bl<T> &b) { Bl<T> z; z.c = a.c + b.c; z.r = (a.r + b.r + ab(z.c) * EPS) * INF; return z; }
template <class T> static inline Bl<T> operator-(const Bl<T> &a, const Bl<T> &b) { Bl<T> z; z.c = a.c - b.c; z.r = (a.r + b.r + ab(z.c) * EPS) * INF; return z; }
template <class T> static inline Bl<T> operator-(const Bl<T> &a) { Bl<T> z; z.c = -a.c; z.r = a.r; return z; }
template <class T> static inline Bl<T> operator*(const Bl<T> &a, const Bl<T> &b) {
    Bl<T> z; z.c = a.c * b.c; z.r = (ab(a.c) * b.r + a.r * (ab(b.c) + b.r) + ab(z.c) * EPS + TINY) * INF; return z; }
static inline VB operator*(const VB &a, const B &b) {
    VB z; z.c = a.c * b.c; z.r = (ab(a.c) * b.r + a.r * (fabs(b.c) + b.r) + ab(z.c) * EPS + TINY) * INF; return z; }
static inline B mk(double c, double r = 0) { return B{c, r}; }
static inline B cst(double c) { return B{c, fabs(c) * EPS}; }
static inline B bcos(B x) { double s = fabs(sin(x.c)) + 3e-16; return B{cos(x.c), (s * x.r + x.r * x.r * .5 + 3e-16) * INF}; }
static inline B bsin(B x) { double s = fabs(cos(x.c)) + 3e-16; return B{sin(x.c), (s * x.r + x.r * x.r * .5 + 3e-16) * INF}; }
static inline B binv(B x) { // 1/x, x away from 0
    double lo = fabs(x.c) - x.r; if (!(lo > 1e-6)) return B{0, 1e300};
    double c = 1 / x.c; return B{c, (x.r / (lo * fabs(x.c)) * (1 + 1e-14) + fabs(c) * 2 * EPS) * INF}; }
static inline double up(B x) { return (x.c + x.r) + fabs(x.c + x.r) * 1e-15; }
static inline double lo(B x) { return (x.c - x.r) - fabs(x.c - x.r) * 1e-15; }
static inline double mag(B x) { return (fabs(x.c) + x.r) * INF; }

// ---------------------------------------------------------------- jets in 4 variables, order 2
static int IX[4][4];
struct J { B v, g[4], h[10]; };
template <int O> static inline J jadd(const J &a, const J &b) { J z; z.v = a.v + b.v; for (int i = 0; i < 4; i++) z.g[i] = a.g[i] + b.g[i]; if (O > 1) for (int i = 0; i < 10; i++) z.h[i] = a.h[i] + b.h[i]; return z; }
template <int O> static inline J jsub(const J &a, const J &b) { J z; z.v = a.v - b.v; for (int i = 0; i < 4; i++) z.g[i] = a.g[i] - b.g[i]; if (O > 1) for (int i = 0; i < 10; i++) z.h[i] = a.h[i] - b.h[i]; return z; }
template <int O> static inline J jscl(const J &a, B s) { J z; z.v = a.v * s; for (int i = 0; i < 4; i++) z.g[i] = a.g[i] * s; if (O > 1) for (int i = 0; i < 10; i++) z.h[i] = a.h[i] * s; return z; }
template <int O> static inline J jmul(const J &a, const J &b) {
    J z; z.v = a.v * b.v;
    for (int i = 0; i < 4; i++) z.g[i] = a.g[i] * b.v + a.v * b.g[i];
    if (O > 1) for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) { int q = IX[i][j]; z.h[q] = (a.h[q] * b.v + a.v * b.h[q]) + (a.g[i] * b.g[j] + a.g[j] * b.g[i]); }
    return z; }
template <int O> static inline J jcmp(const J &a, B f, B f1, B f2) {
    J z; z.v = f; for (int i = 0; i < 4; i++) z.g[i] = f1 * a.g[i];
    if (O > 1) for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) { int q = IX[i][j]; z.h[q] = f1 * a.h[q] + f2 * (a.g[i] * a.g[j]); }
    return z; }
template <int O> static inline J jcos(const J &a) { B c = bcos(a.v), s = bsin(a.v); return jcmp<O>(a, c, -s, -c); }
template <int O> static inline J jsin(const J &a) { B c = bcos(a.v), s = bsin(a.v); return jcmp<O>(a, s, c, -s); }
static thread_local bool bad;
template <int O> static inline J jacos(const J &a) {
    double m = fabs(a.v.c) + a.v.r; if (!(m < 0.99)) { bad = true; m = 0.99; }
    double d = 1 / sqrt(1 - m * m) * (1 + 1e-13);
    B f{acos(a.v.c), (a.v.r * d + 1e-15) * INF};
    // s = sqrt(1-x^2): enclosure through the derivative bound |x|/sqrt(1-x^2) <= m d
    double s0 = sqrt((1 - a.v.c) * (1 + a.v.c)); B s{s0, (a.v.r * m * d + 1e-15) * INF};
    B i = binv(s), f1 = -i, f2 = -(a.v * (i * (i * i)));
    return jcmp<O>(a, f, f1, f2); }
template <int O> static inline J jinv(const J &a) { B i = binv(a.v), i2 = i * i; return jcmp<O>(a, i, -i2, (i2 * i) * mk(2)); }

// ---------------------------------------------------------------- the certificate and its tables
static int K, NJ, SYM; static double DEN; static int P_[NL], Q_[NL];
static double cc[NL][2], al[NL][8][2], be[NL][8][2];
static const int M = 2048, NH = 100, ND = 5;
struct Tab { V d[ND]; V r; };           // derivatives 0..4 at the node
static vector<V> TW;                      // [node][fn(3)][ND]
static V SU[3][ND + 1 + 1];              // sup bounds of derivatives 0..5(6)
static double STEP;
static V VP, VQ, AP, AQ, APQ;
static void die(const char *s) { printf("%s\n", s); exit(1); }
static void load(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) die("no file");
    if (fscanf(f, "%d %d %lf %d", &K, &NJ, &DEN, &SYM) != 4) die("head");
    if (K > NL) die("NL too small");
    for (int k = 0; k < K; k++) {
        double x; if (fscanf(f, "%d %d", &P_[k], &Q_[k]) != 2) die("pq");
        for (int q = 0; q < 2; q++) { if (fscanf(f, "%lf", &x) != 1) die("c"); cc[k][q] = x / DEN; }
        for (int j = 0; j <= NJ; j++) for (int q = 0; q < 2; q++) { if (fscanf(f, "%lf", &x) != 1) die("a"); al[k][j][q] = x / DEN; }
        for (int j = 1; j <= NJ; j++) for (int q = 0; q < 2; q++) { if (fscanf(f, "%lf", &x) != 1) die("b"); be[k][j][q] = x / DEN; }
    }
    double x; if (fscanf(f, "%lf", &x) == 1) die("trailing data");
    fclose(f);
}
static void tables() {
    const Q PI = M_PIq; STEP = 2 * M_PI / M;
    int NS = 256; TW.assign((size_t)M * 3 * ND, V{}); memset(SU, 0, sizeof SU);
    vector<Q> cM(M), sM(M); for (int i = 0; i < M; i++) { cM[i] = cosq(2 * PI * i / M); sM[i] = sinq(2 * PI * i / M); }
    double maxtail = 0;
    for (int k = 0; k < K; k++) for (int fn = 0; fn < 3; fn++) {
        vector<Q> s(NS);
        for (int m = 0; m < NS; m++) {
            Q t = 2 * PI * (m + Q(0.5)) / NS;
            Q ke = P_[k] * (cosq(t) - sinq(t) / sqrtq(3)) + Q_[k] * 2 * sinq(t) / sqrtq(3);
            if (fn == 2) s[m] = cosq(PI * ke);
            else { Q kap = 3 * (Q)cc[k][fn] * cosq(3 * t) / sinq(3 * t);
                for (int j = 0; j <= NJ; j++) kap += (Q)al[k][j][fn] * cosq(6 * j * t);
                for (int j = 1; j <= NJ; j++) kap += (Q)be[k][j][fn] * sinq(6 * j * t);
                s[m] = kap * sinq(PI * ke); }
        }
        vector<Q> a(NH + 1), b(NH + 1);
        for (int n = 0; n <= NH; n++) { Q x = 0, y = 0; for (int m = 0; m < NS; m++) { int e = (int)((long long)n * (2 * m + 1) % (2 * NS)); Q an = PI * e / NS; x += s[m] * cosq(an); y += s[m] * sinq(an); }
            a[n] = 2 * x / NS; b[n] = 2 * y / NS; if (n == 0) { a[0] /= 2; b[0] = 0; } }
        for (int j = 0; j <= ND + 1; j++) { Q S = 0, pw = 1; for (int n = 0; n <= NH; n++) { pw = 1; for (int l = 0; l < j; l++) pw *= n; S += pw * sqrtq(a[n] * a[n] + b[n] * b[n]); }
            SU[fn][j][k] = (double)S * (1 + 1e-14) + 1e-18; }
        maxtail = max(maxtail, (double)(fabsq(a[NH]) + fabsq(b[NH]) + fabsq(a[70]) + fabsq(b[70])));
        #pragma omp parallel for
        for (int i = 0; i < M; i++) { Q D[ND] = {0};
            for (int n = 0; n <= NH; n++) { Q c = cM[(long long)n * i % M], z = sM[(long long)n * i % M];
                Q u = a[n] * c + b[n] * z, v = -a[n] * z + b[n] * c, nn = n; // f, f'/n
                D[0] += u; D[1] += nn * v; D[2] -= nn * nn * u; D[3] -= nn * nn * nn * v; D[4] += nn * nn * nn * nn * u; }
            for (int j = 0; j < ND; j++) TW[((size_t)i * 3 + fn) * ND + j][k] = (double)D[j]; }
    }
    printf("tables: %d nodes, Fourier coefficients at |n|=70 and 100 sum to at most %.1e\n", M, maxtail);
    for (int k = 0; k < NL; k++) { VP[k] = P_[k]; VQ[k] = Q_[k]; AP[k] = abs(P_[k]); AQ[k] = abs(Q_[k]); APQ[k] = AP[k] + AQ[k]; }
}
// values of derivative j <= O of w_re, w_im, C at the ball t
template <int O> static inline void look(B t, VB out[3][3]) {
    double q = nearbyint(t.c / STEP), dl = t.c - q * STEP, rt = t.r + 2e-14, dm = STEP * .5000001 + 2e-14;
    long long i = ((long long)q % M + M) % M; const V *T0 = &TW[(size_t)i * 3 * ND];
    double p1 = dl, p2 = dl * dl / 2, p3 = dl * dl * dl / 6, p4 = dl * dl * dl * dl / 24;
    double e5 = dm * dm * dm * dm * dm / 120 * 1.0001, e4 = dm * dm * dm * dm / 24 * 1.0001, e3 = dm * dm * dm / 6 * 1.0001, e2 = dm * dm / 2 * 1.0001;
    for (int f = 0; f < 3; f++) { const V *T = T0 + f * ND; const V *S = SU[f];
        V D0 = T[0] + (T[1] * p1 + (T[2] * p2 + (T[3] * p3 + T[4] * p4)));
        V D1 = T[1] + (T[2] * p1 + (T[3] * p2 + T[4] * p3));
        V D2 = T[2] + (T[3] * p1 + T[4] * p2);
        out[f][0].c = D0; out[f][1].c = D1;
        out[f][0].r = (S[5] * e5 + (S[0] + S[1]) * 2e-15 + rt * (ab(D1) + S[5] * e4 + S[1] * 1e-14) + (rt * rt * .5) * S[2]) * INF;
        out[f][1].r = (S[5] * e4 + (S[1] + S[2]) * 2e-15 + rt * (ab(D2) + S[5] * e3 + S[2] * 1e-14) + (rt * rt * .5) * S[3]) * INF;
        if (O > 1) { V D3 = T[3] + T[4] * p1; out[f][2].c = D2;
            out[f][2].r = (S[5] * e3 + (S[2] + S[3]) * 2e-15 + rt * (ab(D3) + S[5] * e2 + S[3] * 1e-14) + (rt * rt * .5) * S[4]) * INF; }
    }
}
struct CV { VB re, im; };
static inline CV cmul(const CV &a, const CV &b) { return CV{a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static inline CV cadd(const CV &a, const CV &b) { return CV{a.re + b.re, a.im + b.im}; }
static inline CV cscl(const CV &a, const B &s) { return CV{a.re * s, a.im * s}; }
static inline CV cmulr(const CV &a, const VB &s) { return CV{a.re * s, a.im * s}; }
static inline CV ci(const CV &a) { return CV{-a.im, a.re}; }

struct Res { CV G[15]; J ex; };
static B PI3, PI6, PIb, SQ3I, TWOPI, HALF, SIXTH, S34;
template <int O> static void eval(const B y[4], int chart, Res &R) {
    J Y[4], b[3], L[3];
    for (int i = 0; i < 4; i++) { Y[i].v = y[i]; for (int j = 0; j < 4; j++) Y[i].g[j] = mk(i == j); for (int j = 0; j < 10; j++) Y[i].h[j] = mk(0); }
    auto shift = [&](J a, B s) { a.v = a.v + s; return a; };
    auto neg = [&](J a) { return jscl<2>(a, mk(-1)); };
    b[0] = shift(neg(Y[0]), PI3); b[1] = shift(neg(Y[1]), PI3);
    if (chart == 0) b[2] = shift(neg(Y[2]), PI3); else b[2] = shift(jsub<2>(Y[2], jadd<2>(Y[0], Y[1])), PI6);
    for (int i = 0; i < 3; i++) L[i] = jscl<O>(jcos<O>(b[i]), mk(2));
    J q1 = jmul<O>(L[0], L[0]), q2 = jmul<O>(L[1], L[1]), q3 = jmul<O>(L[2], L[2]);
    J i3 = jinv<O>(L[2]), i23 = jmul<O>(jinv<O>(L[1]), i3), i13 = jmul<O>(jinv<O>(L[0]), i3);
    J A1 = jacos<O>(jscl<O>(jmul<O>(jsub<O>(jadd<O>(q2, q3), q1), i23), HALF));
    J A2 = jacos<O>(jscl<O>(jmul<O>(jsub<O>(jadd<O>(q1, q3), q2), i13), HALF));
    J t[3]; t[2] = Y[3]; t[0] = shift(jsub<2>(Y[3], A2), PIb); t[1] = shift(jadd<2>(Y[3], A1), PIb);
    R.ex = jscl<O>(jmul<O>(jmul<O>(L[1], L[2]), jsin<O>(A1)), HALF); R.ex.v = R.ex.v - S34;
    J vx[3], vy[3];
    for (int i : {0, 2}) { vx[i] = jmul<O>(L[i], jcos<O>(t[i])); vy[i] = jmul<O>(L[i], jsin<O>(t[i])); }
    vx[1] = jscl<O>(jadd<O>(vx[0], vx[2]), mk(-1)); vy[1] = jscl<O>(jadd<O>(vy[0], vy[2]), mk(-1));
    int NC = O > 1 ? 15 : 5;
    for (int q = 0; q < NC; q++) memset(&R.G[q], 0, sizeof(CV));
    for (int e = 0; e < 3; e++) {
        J mx = jscl<O>(jsub<O>(vx[(e + 2) % 3], vx[(e + 1) % 3]), SIXTH), my = jscl<O>(jsub<O>(vy[(e + 2) % 3], vy[(e + 1) % 3]), SIXTH);
        J yy = jscl<O>(my, SQ3I); J al_ = jscl<O>(jsub<O>(mx, yy), TWOPI), be_ = jscl<O>(yy, TWOPI * mk(2));
        J s1 = jadd<O>(t[e], b[e]), s2 = jsub<O>(t[e], b[e]);
        VB W1[3][3], W2[3][3]; look<O>(s1.v, W1); look<O>(s2.v, W2);
        // exp(i theta), theta = p alpha + q beta
        CV E0; { B ca{cos(al_.v.c), 3e-16}, sa{sin(al_.v.c), 3e-16}, cb{cos(be_.v.c), 3e-16}, sb{sin(be_.v.c), 3e-16};
            B pr[9], pi[9], qr[9], qi[9]; const int Z = 4; pr[Z] = qr[Z] = mk(1); pi[Z] = qi[Z] = mk(0);
            for (int n = 1; n <= 4; n++) { pr[Z + n] = pr[Z + n - 1] * ca - pi[Z + n - 1] * sa; pi[Z + n] = pr[Z + n - 1] * sa + pi[Z + n - 1] * ca; pr[Z - n] = pr[Z + n]; pi[Z - n] = -pi[Z + n];
                qr[Z + n] = qr[Z + n - 1] * cb - qi[Z + n - 1] * sb; qi[Z + n] = qr[Z + n - 1] * sb + qi[Z + n - 1] * cb; qr[Z - n] = qr[Z + n]; qi[Z - n] = -qi[Z + n]; }
            V rth = (AP * al_.v.r + AQ * be_.v.r) * INF; V r2 = rth * rth * .5;
            for (int k = 0; k < NL; k++) { B x = pr[Z + P_[k]] * qr[Z + Q_[k]] - pi[Z + P_[k]] * qi[Z + Q_[k]], z = pr[Z + P_[k]] * qi[Z + Q_[k]] + pi[Z + P_[k]] * qr[Z + Q_[k]];
                E0.re.c[k] = x.c; E0.re.r[k] = x.r; E0.im.c[k] = z.c; E0.im.r[k] = z.r; }
            V rr = E0.re.r + (ab(E0.im.c) + E0.im.r) * rth + r2, ri = E0.im.r + (ab(E0.re.c) + E0.re.r) * rth + r2; E0.re.r = rr * INF; E0.im.r = ri * INF; }
        CV w1[3], w2[3]; for (int j = 0; j <= O; j++) { w1[j] = CV{W1[0][j], W1[1][j]}; w2[j] = CV{W2[0][j], W2[1][j]}; }
        VB *C1 = W1[2], *C2 = W2[2];
        CV E = cadd(cmulr(w1[0], C2[0]), cmulr(w2[0], C1[0]));
        CV Ea = cadd(cmulr(w1[1], C2[0]), cmulr(w2[0], C1[1])), Eb = cadd(cmulr(w1[0], C2[1]), cmulr(w2[1], C1[0]));
        VB th[4]; for (int j = 0; j < 4; j++) th[j] = VB{VP, V{}} * al_.g[j] + VB{VQ, V{}} * be_.g[j];
        CV iE = ci(E);
        R.G[0] = cadd(R.G[0], cmul(E, E0));
        for (int j = 0; j < 4; j++) { CV D = cadd(cadd(cscl(Ea, s1.g[j]), cscl(Eb, s2.g[j])), cmulr(iE, th[j])); R.G[1 + j] = cadd(R.G[1 + j], cmul(D, E0)); }
        if (O > 1) {
            CV Eaa = cadd(cmulr(w1[2], C2[0]), cmulr(w2[0], C1[2])), Eab = cadd(cmulr(w1[1], C2[1]), cmulr(w2[1], C1[1])), Ebb = cadd(cmulr(w1[0], C2[2]), cmulr(w2[2], C1[0]));
            CV iEa = ci(Ea), iEb = ci(Eb);
            for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) { int q = IX[i][j];
                CV D = cscl(Eaa, s1.g[i] * s1.g[j]);
                D = cadd(D, cscl(Eab, s1.g[i] * s2.g[j] + s2.g[i] * s1.g[j]));
                D = cadd(D, cscl(Ebb, s2.g[i] * s2.g[j]));
                D = cadd(D, cadd(cscl(Ea, s1.h[q]), cscl(Eb, s2.h[q])));
                VB thq = VB{VP, V{}} * al_.h[q] + VB{VQ, V{}} * be_.h[q];
                D = cadd(D, cmulr(iE, thq));
                D = cadd(D, cmulr(iEa, th[j] * s1.g[i] + th[i] * s1.g[j]));
                D = cadd(D, cmulr(iEb, th[j] * s2.g[i] + th[i] * s2.g[j]));
                VB tt = th[i] * th[j]; D.re = D.re - E.re * tt; D.im = D.im - E.im * tt;
                R.G[5 + q] = cadd(R.G[5 + q], cmul(D, E0)); }
        }
    }
}
static inline double sumabs(const CV &g) { double s = 0; V a = ab(g.re.c) + g.re.r, b = ab(g.im.c) + g.im.r; for (int k = 0; k < K; k++) s += sqrt(a[k] * a[k] + b[k] * b[k]); return s * (1 + 1e-13); }
static inline double hsum(const V &x) { double s = 0; for (int k = 0; k < NL; k++) s += x[k]; return s; }

// ---------------------------------------------------------------- position torus
static const int LV = 4; static vector<V> PR[LV], PI_[LV]; static int GS[LV] = {16, 32, 64, 128};
static void postab() { for (int l = 0; l < LV; l++) { int g = GS[l]; PR[l].resize(g * g); PI_[l].resize(g * g);
        for (int a = 0; a < g; a++) for (int b = 0; b < g; b++) for (int k = 0; k < NL; k++) { // node ((a+.5)/g,(b+.5)/g); exact residue of (p(2a+1)+q(2b+1)) mod 2g
            long long e = ((long long)P_[k] * (2 * a + 1) + (long long)Q_[k] * (2 * b + 1)) % (2 * g); double an = M_PI * (double)e / g; PR[l][a * g + b][k] = cos(an); PI_[l][a * g + b][k] = sin(an); } } }
struct Poly { V re, im; double S0, S1, S2, err; }; // Re sum G_k e^{2 pi i k.c}; S1,S2: bounds of derivatives along (+-1,+-1)
static inline Poly mkp(const CV &g) { Poly p; p.re = g.re.c; p.im = g.im.c; V a = ab(p.re), b = ab(p.im); double s0 = 0, s1 = 0, s2 = 0;
    for (int k = 0; k < K; k++) { double m = sqrt(a[k] * a[k] + b[k] * b[k]), n = 2 * M_PI * APQ[k]; s0 += m; s1 += m * n; s2 += m * n * n; }
    p.S0 = s0 * (1 + 1e-13); p.S1 = s1 * (1 + 1e-13); p.S2 = s2 * (1 + 1e-13); p.err = (hsum(g.re.r) + hsum(g.im.r)) * (1 + 1e-13) + 2e-14 * s0; return p; }
static inline double pev(const Poly &p, int l, int ix) { return hsum(p.re * PR[l][ix] - p.im * PI_[l][ix]); }
static const double T2 = 2 * M_PI;
// is  sup_c [ sg*F0(c) + sum_i r_i |F_i(c) - e_i| ] <= thr ?
static bool supok(const Poly &F0, double sg, int n, const Poly *Fi, const double *ri, const double *ei, double thr) {
    if (!isfinite(thr)) return false;
    double e = F0.err; for (int i = 0; i < n; i++) e += ri[i] * Fi[i].err; thr -= e * 1.0001 + 1e-15 * fabs(thr);
    double sg1 = 0; for (int i = 0; i < n; i++) sg1 += ri[i] * Fi[i].S1; sg1 *= 1 + 1e-13;
    { double c = F0.S0; for (int i = 0; i < n; i++) c += ri[i] * (Fi[i].S0 + fabs(ei[i])); if (c * (1 + 1e-12) <= thr) return true; }
    V ur = -F0.im * VP * T2, ui = F0.re * VP * T2, vr = -F0.im * VQ * T2, vi = F0.re * VQ * T2; // derivative coefficients
    struct N { int l, a, b; }; N st[256]; int sp = 0;
    for (int a0 = 0; a0 < 16; a0++) for (int b0 = 0; b0 < 16; b0++) { st[sp++] = N{0, a0, b0};
        while (sp) { N q = st[--sp]; int g = GS[q.l], ix = q.a * g + q.b; double h = .5 / g; const V &cr = PR[q.l][ix], &si = PI_[q.l][ix];
            double v = sg * hsum(F0.re * cr - F0.im * si); for (int i = 0; i < n; i++) v += ri[i] * fabs(pev(Fi[i], q.l, ix) - ei[i]);
            if (v > thr) return false;
            v += h * sg1; if (v + h * F0.S1 <= thr - 1e-13 * F0.S1) continue;
            double gu = fabs(hsum(ur * cr - ui * si)), gv = fabs(hsum(vr * cr - vi * si));
            if (v + h * (gu + gv) + .5 * h * h * F0.S2 <= thr - 1e-12 * F0.S1) continue;
            if (q.l == LV - 1) return false;
            for (int x = 0; x < 4; x++) st[sp++] = N{q.l + 1, 2 * q.a + (x & 1), 2 * q.b + (x >> 1)}; } }
    return true; }

// ---------------------------------------------------------------- boxes
struct Box { double c[4], r[4]; int ch; };
static double CC; static double LAM = 0.35;
static bool outside(const Box &b) { double l[3], h[3]; for (int i = 0; i < 3; i++) l[i] = b.c[i] - b.r[i], h[i] = b.c[i] + b.r[i]; const double m = 1e-9, P = M_PI;
    if (b.ch == 0) return l[2] > P / 12 + m || l[0] > h[2] + m || l[1] > h[2] + m;
    return h[2] + P / 6 - l[0] - l[1] < -m || l[2] + P / 6 - h[0] - h[1] > P / 4 + m || l[2] - P / 6 - h[1] > m || l[2] - P / 6 - h[0] > m || h[2] + 5 * P / 6 - 2 * (l[0] + l[1]) < P / 2 - m; }
static atomic<long long> nbox, nV, nM, nC, nO; static atomic<bool> stop_; static Box failb; static double minr = 1;
static double upperV(const Box &b, Res &R0, Res &R1, double H[4][4], double &Q) { // fills jets and the quadratic term; returns -inf unless usable
    B y0[4], y1[4]; for (int i = 0; i < 4; i++) y0[i] = mk(b.c[i]), y1[i] = mk(b.c[i], b.r[i] * (1 + 1e-15)); bad = false;
    eval<1>(y0, b.ch, R0); eval<2>(y1, b.ch, R1); Q = 0; B Cb = mk(CC);
    for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) { int q = IX[i][j]; double s = sumabs(R1.G[5 + q]); B x = Cb * R1.ex.h[q]; H[i][j] = H[j][i] = s + mag(x);
        if (i == j) Q += .5 * b.r[i] * b.r[i] * max(0., s - lo(x)); else Q += b.r[i] * b.r[j] * H[i][j]; }
    Q *= 1 + 1e-12; return 0; }
// 1 closed, 0 split (axis in ax)
static int work(Box &b, int &ax) {
    Res R0, R1; double H[4][4], Q; B Cb = mk(CC);
    for (int it = 0; it < 8; it++) {
        if (b.r[0] == 0 && b.r[1] == 0 && b.r[2] == 0 && b.c[0] == 0 && b.c[1] == 0 && b.c[2] == 0) { nC++; return 1; }
        upperV(b, R0, R1, H, Q);
        double big = max(b.r[0], max(b.r[1], b.r[2]));
        if (bad || !isfinite(Q)) { ax = 0; for (int i = 1; i < 4; i++) if (b.r[i] > b.r[ax]) ax = i; return 0; }
        Poly F0 = mkp(R0.G[0]), Fi[4]; double e[4], ee[4]; for (int i = 0; i < 4; i++) { Fi[i] = mkp(R0.G[1 + i]); B x = Cb * R0.ex.g[i]; e[i] = x.c; ee[i] = x.r; }
        double thr = lo(Cb * R0.ex.v) - Q; for (int i = 0; i < 4; i++) thr -= b.r[i] * ee[i] * 1.0001;
        if (supok(F0, 1, 4, Fi, b.r, e, thr)) { nV++; return 1; }
        bool ch = false;
        if (big < .1) for (int i = 0; i < 3; i++) if (b.r[i] > 0) { double Rr = 0; for (int j = 0; j < 4; j++) Rr += b.r[j] * H[i][j]; Rr = Rr * (1 + 1e-12) + ee[i];
            int s = 0; if (supok(Fi[i], 1, 0, 0, 0, 0, e[i] - Rr - 1e-13)) s = -1; else if (supok(Fi[i], -1, 0, 0, 0, 0, -e[i] - Rr - 1e-13)) s = 1;
            if (s) { double z = b.c[i] + s * b.r[i]; b.c[i] = z; b.r[i] = 0; ch = true; nM++; break; } }
        if (!ch) { double best = -1; for (int i = 0; i < 4; i++) { double s = LAM * (Fi[i].S0 + fabs(e[i])); for (int j = 0; j < 4; j++) s += b.r[j] * H[i][j]; s *= b.r[i]; if (s > best) best = s, ax = i; } return 0; }
    }
    ax = 0; for (int i = 1; i < 4; i++) if (b.r[i] > b.r[ax]) ax = i; return 0; }

// F(T) straight from the statement of FLOOR:MW: vertices, apex points, unit steps (long double)
typedef long double LD;
static LD kapw(int k, LD t, int part) { LD s = 3 * (LD)cc[k][part] * cosl(3 * t) / sinl(3 * t); for (int j = 0; j <= NJ; j++) s += (LD)al[k][j][part] * cosl(6 * j * t); for (int j = 1; j <= NJ; j++) s += (LD)be[k][j][part] * sinl(6 * j * t); return s; }
static LD unitstep(const LD *a, const LD *b) { LD dx = b[0] - a[0], dy = b[1] - a[1], t = atan2l(dy, dx), s = 0, r3 = sqrtl(3.0L), pi = M_PIl;
    for (int k = 0; k < K; k++) { LD kx = P_[k], ky = (2 * Q_[k] - P_[k]) / r3; LD w = sinl(pi * (kx * dx + ky * dy)), ph = 2 * pi * (kx * (a[0] + b[0]) / 2 + ky * (a[1] + b[1]) / 2); s += w * (kapw(k, t, 0) * cosl(ph) - kapw(k, t, 1) * sinl(ph)); } return s; }
static LD Phi(const LD *p, const LD *q) { LD dx = q[0] - p[0], dy = q[1] - p[1], L = sqrtl(dx * dx + dy * dy), h = sqrtl(max((LD)0, 1 - L * L / 4)), s = 0;
    for (int e = -1; e <= 1; e += 2) { LD m[2] = {(p[0] + q[0]) / 2 - e * h * dy / L, (p[1] + q[1]) / 2 + e * h * dx / L}; s += unitstep(p, m) + unitstep(m, q); } return s / 2; }
// triangle from the box coordinates; returns F, sets ex and circumradius
static LD direct(const double *y, int ch, LD u, LD v, LD &ex, LD &Rc, LD *Ls) { LD pi = M_PIl, b[3] = {pi / 3 - y[0], pi / 3 - y[1], ch ? y[2] + pi / 6 - y[0] - y[1] : pi / 3 - y[2]}, L[3]; for (int i = 0; i < 3; i++) Ls[i] = L[i] = 2 * cosl(b[i]);
    LD A1 = acosl((L[1] * L[1] + L[2] * L[2] - L[0] * L[0]) / (2 * L[1] * L[2])); LD p1[2] = {0, 0}, p2[2] = {L[2] * cosl(y[3]), L[2] * sinl(y[3])}, p3[2] = {L[1] * cosl(y[3] + A1), L[1] * sinl(y[3] + A1)};
    LD cx = u + v / 2 - (p1[0] + p2[0] + p3[0]) / 3; // c with k.c = p u + q v : c = u e(0) + v e(60)
    LD cy = v * sqrtl(3.0L) / 2 - (p1[1] + p2[1] + p3[1]) / 3; for (LD *p : {p1, p2, p3}) p[0] += cx, p[1] += cy;
    ex = L[1] * L[2] * sinl(A1) / 2 - sqrtl(3.0L) / 4; Rc = L[0] / (2 * sinl(A1)); return Phi(p1, p2) + Phi(p2, p3) + Phi(p3, p1); }

static void selftest(long N) {
    mt19937_64 g(274); uniform_real_distribution<double> U(0, 1); long tested = 0, viol = 0, sg = 0; double tight = -1e9, worst = -1e9; long adm = 0;
    double maxratio = 0;
    for (long it = 0; it < N; it++) { Box b; b.ch = U(g) < .8; double sc = pow(10, -1 - 3.5 * U(g));
        for (int i = 0; i < 3; i++) { b.r[i] = sc * (.3 + .7 * U(g)); double z = (b.ch ? 1.05 : .26) * U(g); if (U(g) < .4) z = 3 * sc * U(g); b.c[i] = b.r[i] + z; } b.r[3] = sc * (.3 + .7 * U(g)); b.c[3] = 6.3 * U(g);
        if (outside(b)) continue;
        Res R0, R1; double H[4][4], Q; upperV(b, R0, R1, H, Q); if (bad || !isfinite(Q)) continue; tested++;
        for (int s = 0; s < 60; s++) { double y[4], o[4]; for (int i = 0; i < 4; i++) { double z = 2 * U(g) - 1; if (U(g) < .5) z = z < 0 ? -1 : 1; o[i] = z * b.r[i]; y[i] = b.c[i] + o[i]; }
            double u = U(g), v = U(g); LD ex, Rc, Ls[3]; LD F = direct(y, b.ch, u, v, ex, Rc, Ls);
            auto pt = [&](const CV &G) { double z = 0; for (int k = 0; k < K; k++) { double an = 2 * M_PI * (P_[k] * u + Q_[k] * v); z += G.re.c[k] * cos(an) - G.im.c[k] * sin(an); } return z; };
            double T = pt(R0.G[0]), q = 0; for (int i = 0; i < 4; i++) T += o[i] * pt(R0.G[1 + i]); T -= R0.ex.v.c; for (int i = 0; i < 4; i++) T -= o[i] * R0.ex.g[i].c;
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) q += .5 * b.r[i] * b.r[j] * H[i][j];
            double d = fabs((double)(F - ex) - T); if (d > q + 1e-11) viol++; tight = max(tight, d / (q + 1e-11)); // |f - Taylor1| <= quadratic term
            if (Rc <= 1 && Ls[0] >= 1 && Ls[1] >= 1 && Ls[2] >= 1) { adm++; if (ex > 1e-6) maxratio = max(maxratio, (double)(F / ex)); }
        } }
    printf("self-test: %ld boxes, %ld violations of |f - linear part| <= quadratic term, largest share used %.4f; %ld admissible samples, largest F/ex %.4f\n", tested, viol, tight, adm, maxratio); (void)worst; (void)sg;
    // the position bound against samples
    long bad2 = 0, ok2 = 0; for (int it = 0; it < 400; it++) { B y[4]; int ch = it & 1; for (int i = 0; i < 3; i++) y[i] = mk((ch ? .5 : .25) * U(g)); y[3] = mk(6.3 * U(g)); Res R; bad = false; eval<1>(y, ch, R); if (bad) continue; Poly p = mkp(R.G[0]); double m = -1e9;
        for (int s = 0; s < 40000; s++) { double u = U(g), v = U(g), z = 0; for (int k = 0; k < K; k++) z += p.re[k] * cos(2 * M_PI * (P_[k] * u + Q_[k] * v)) - p.im[k] * sin(2 * M_PI * (P_[k] * u + Q_[k] * v)); m = max(m, z); }
        if (supok(p, 1, 0, 0, 0, 0, m - 1e-9)) bad2++; if (supok(p, 1, 0, 0, 0, 0, m + .01 * p.S0)) ok2++; }
    printf("position bound: accepted a level below a sampled value %ld times (must be 0); accepted sampled max + 1%% of the coefficient sum %ld of 400\n", bad2, ok2);
}
int main(int ac, char **av) {
    if (ac < 5) die("usage: own COEF num den cores [test N]"); int q = 0; for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) IX[i][j] = IX[j][i] = q++;
    PIb = B{M_PI, 1.3e-16}; PI3 = PIb * binv(mk(3)); PI6 = PIb * binv(mk(6)); TWOPI = PIb * mk(2); HALF = mk(.5); SIXTH = binv(mk(6)); SQ3I = B{1 / sqrt(3.), 2e-16}; S34 = B{sqrt(3.) / 4, 2e-16};
    load(av[1]); CC = atof(av[2]) / atof(av[3]); omp_set_num_threads(atoi(av[4])); tables(); postab();
    double px = 0, py = 0; for (int k = 0; k < K; k++) { px += cc[k][0] * P_[k]; py += cc[k][0] * (2 * Q_[k] - P_[k]) / sqrt(3.); }
    printf("%s: %d waves, J=%d, C=%.6f, P=(%.8f, %.8f), |P|=%.8f\n", av[1], K, NJ, CC, M_PI * px, M_PI * py, M_PI * hypot(px, py)); fflush(stdout);
    if (ac > 6 && !strcmp(av[5], "test")) { selftest(atol(av[6])); return 0; }
    long long maxb = ac > 6 && !strcmp(av[5], "maxboxes") ? atoll(av[6]) : 4000000000LL; if (ac > 7) LAM = atof(av[7]);
    vector<Box> init; { double r0 = 1.125 / 16; for (int a = 0; a < 16; a++) for (int b = 0; b < 16; b++) for (int c = 0; c < 16; c++) for (int d = 0; d < 51; d++) { Box x; x.ch = 1; double tr = .0625; x.r[0] = x.r[1] = x.r[2] = r0 / 2; x.r[3] = tr; x.c[0] = (a + .5) * r0; x.c[1] = (b + .5) * r0; x.c[2] = (c + .5) * r0; x.c[3] = (2 * d + 1) * tr; if (!outside(x)) init.push_back(x); } }
    { double r0 = .28125 / 4; for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) for (int d = 0; d < 51; d++) { Box x; x.ch = 0; double tr = .0625; x.r[0] = x.r[1] = x.r[2] = r0 / 2; x.r[3] = tr; x.c[0] = (a + .5) * r0; x.c[1] = (b + .5) * r0; x.c[2] = (c + .5) * r0; x.c[3] = (2 * d + 1) * tr; if (!outside(x)) init.push_back(x); } }
    shuffle(init.begin(), init.end(), mt19937(1)); if (getenv("SAMPLE")) { init.resize(atoi(getenv("SAMPLE"))); printf("SAMPLE of the starting boxes only: proves nothing\n"); }
    if (getenv("PART")) { int a, b; if (sscanf(getenv("PART"), "%d/%d", &a, &b) != 2 || a < 0 || a >= b) die("PART"); vector<Box> keep; for (size_t i = 0; i < init.size(); i++) if ((int)(i % b) == a) keep.push_back(init[i]); printf("PART %d of %d (0-based, by index mod %d) of %zu starting boxes\n", a, b, b, init.size()); init = keep; }
    // MIRROR=1: the coefficients are mirror symmetric (checked exactly on the integers, sk274_exact_out.txt), and the mirror swaps edges 1 and 2, so y1 >= y2 is enough; both charts have equal, aligned radii in y1 and y2
    if (getenv("MIRROR")) { vector<Box> keep; for (auto &x : init) { if (x.r[0] != x.r[1]) die("MIRROR"); if (x.c[0] >= x.c[1]) keep.push_back(x); } printf("MIRROR: %zu of %zu starting boxes, y1 >= y2\n", keep.size(), init.size()); init = keep; } printf("%zu starting boxes\n", init.size()); fflush(stdout);
    double t0 = omp_get_wtime(); atomic<long> done{0}; stop_ = false;
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t s = 0; s < init.size(); s++) { if (stop_) continue; vector<Box> st{init[s]};
        while (!st.empty() && !stop_) { Box b = st.back(); st.pop_back(); if (outside(b)) { nO++; continue; } long long n = ++nbox; int ax = 0; int w = work(b, ax); if (w) continue;
            if (b.r[ax] < 1e-9 || n > maxb) {
                #pragma omp critical
                if (!stop_) { failb = b; stop_ = true; } break; }
            Box l = b, h = b; double r = b.r[ax] / 2; l.r[ax] = h.r[ax] = r; l.c[ax] = b.c[ax] - r; h.c[ax] = b.c[ax] + r; st.push_back(l); st.push_back(h); }
        long d = ++done; if (d % (init.size() / 20 + 1) == 0) { printf("  %ld of %zu, %lld boxes, %.0f s\n", d, init.size(), (long long)nbox, omp_get_wtime() - t0); fflush(stdout); } }
    if (stop_) { printf("NOT CLOSED (C=%.6f) after %lld boxes, %.0f s; chart %d centre %.12g %.12g %.12g turn %.12g radii %.3g %.3g %.3g %.3g\n", CC, (long long)nbox, omp_get_wtime() - t0, failb.ch, failb.c[0], failb.c[1], failb.c[2], failb.c[3], failb.r[0], failb.r[1], failb.r[2], failb.r[3]);
        LD ex, Rc, Ls[3]; double m = -1e9; for (int i = 0; i < 64; i++) for (int j = 0; j < 64; j++) m = max(m, (double)direct(failb.c, failb.ch, i / 64., j / 64., ex, Rc, Ls)); printf("  there: sides %.6Lf %.6Lf %.6Lf, R %.6Lf, ex %.6Le, largest F/ex on 64x64 positions %.6f\n", Ls[0], Ls[1], Ls[2], Rc, ex, m / (double)ex); return 1; }
    printf("CLOSED: F <= %.6f ex for %s; %lld boxes (V %lld, corner %lld, moved to a face %lld, outside %lld), %.0f s\n", CC, av[1], (long long)nbox, (long long)nV, (long long)nC, (long long)nM, (long long)nO, omp_get_wtime() - t0);
    return 0; }
