"""cert2_safe.cpp = cert2_tight.cpp with the coding points of Codex's reading (2026-12-22) repaired; no bound and no test is loosened.
    python -X utf8 -B data/erdos-99/codexcore/certificate/mk_safe.py"""
import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[1] / "hoop/wholereview2/certs/cert2_tight.cpp"
raw = SRC.read_bytes().replace(b"\r\n", b"\n")
assert "0ad5febf6376ece7fcc9ea8b2a64bac87cc1fd946fda96705e26974ca1f7fc86" in (hashlib.sha256(raw).hexdigest(), hashlib.sha256(SRC.read_bytes()).hexdigest())
t = raw.decode("utf-8")


def sub(o, n):
    global t
    assert t.count(o) == 1, (t.count(o), o[:80])
    t = t.replace(o, n)


# 1. the maximum of two tables: explicit loops over the rows of s and c, no pointer that runs across rows
sub("static vector<Node> TB; static vector<Sup> SP[LV];", """static inline void supmax(const Sup& x, const Sup& y, Sup& o) {                 // entry by entry, row by row
    for (int d = 0; d < 4; d++) {
#pragma omp simd
        for (int k = 0; k < KM; k++) { o.s[d][k] = max(x.s[d][k], y.s[d][k]); o.c[d][k] = max(x.c[d][k], y.c[d][k]); }
    }
}
static vector<Node> TB; static vector<Sup> SP[LV];""")
sub("{ const double *x = &SP[l - 1][2 * n].s[0][0], *y = &SP[l - 1][2 * n + 1].s[0][0]; double* z = &SP[l][n].s[0][0]; for (size_t k = 0; k < sizeof(Sup) / 8; k++) z[k] = max(x[k], y[k]); }",
    "supmax(SP[l - 1][2 * n], SP[l - 1][2 * n + 1], SP[l][n]);")
sub("""    int n = NT >> l; const double *x = &SP[l][((i % n) + n) % n].s[0][0], *y = &SP[l][((j % n) + n) % n].s[0][0]; double* z = &o.s[0][0];
#pragma omp simd
    for (int k = 0; k < (int)(sizeof(Sup) / 8); k++) z[k] = max(x[k], y[k]);
""", "    int n = NT >> l; supmax(SP[l][((i % n) + n) % n], SP[l][((j % n) + n) % n], o);\n")
# 2. the guesses from the library's acos: their range is checked too (0 <= guess <= pi for the bound, <= pi/2 for the value)
sub("double u = acos(min(1.0, .5 * Ll)) + 1e-9; I s2, c2;", "double u = acos(min(1.0, .5 * Ll)) + 1e-9; if (!(u >= 0 && u <= 3.1)) { fprintf(stderr, \"acos out of range\\n\"); abort(); } I s2, c2;")
sub("double g = acos(.5 * L[j].v.m); I sg, cg;", "double g = acos(.5 * L[j].v.m); if (!(g >= 0 && g <= 1.5707963)) { fprintf(stderr, \"acos out of range\\n\"); abort(); } I sg, cg;")
# 3. the zero shapes are the corners of charts 1 and 2 only
sub("    if (b.r[0] == 0 && b.r[1] == 0", "    if (b.chart < 3 && b.r[0] == 0 && b.r[1] == 0")
assert t.count("[0][0], *y") == 0
out = t.encode("utf-8")
(HERE / "cert2_safe.cpp").write_bytes(out)
print("cert2_safe.cpp sha256", hashlib.sha256(out).hexdigest())
