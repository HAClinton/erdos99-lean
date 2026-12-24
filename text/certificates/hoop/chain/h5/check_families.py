"""h5: conditions (A1) to (A5), F0 and C0 of the seven families of walls.json, by the two programs of two authors (push WALLGAP's check_walls.check, referee sk280's sk280_exact.family),
without any certificate of lists. Compares the two and the constants used in final_numbers.py (all rounded up).
usage: check_families.py walls.json"""
import json
import os
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("wallgap", "wallgapreview"):
    sys.path.insert(0, os.path.join(HERE, "..", "..", d))
import check_walls
import sk280_exact
from final_numbers import FAM

W = json.load(open(sys.argv[1]))
assert [tuple(e["v"]) for e in W] == [f[0] for f in FAM]
ok = True
for e, (v, X, F0, C) in zip(W, FAM):
    a = check_walls.check(e, Q(e["X"], 10 ** 6))
    b = sk280_exact.family(e, say=lambda s: None)
    good = e["X"] == X and max(a[0], b[0]) <= Q(F0) and max(a[1], b[1]) <= Q(C)
    ok &= good
    print("v = (%d,%d), X = %d/10^6, windows %d, points in the file %d: F0 <= %s, C0 <= %s: both programs: %s; T0 (rounded up) <= %s" % (
        *v, X, len(e["windows"]), sum(len(w["A"]) + len(w["EL"]) + sum(map(len, w["ER"])) for w in e["windows"]), F0, C, good, check_walls.ceil6(a[3])))
    for w in e["windows"]:
        print("     k = %d, |A| = %d, |E| = %d, |F_r| = %s, lo = %.6f, hi = %.6f" % (w["k"], len(w["A"]), len(w["EL"]), [len(z) for z in w["ER"]], w["lo"] / 2 ** 40, w["hi"] / 2 ** 40))
print("ALL SEVEN FAMILIES PASS BOTH PROGRAMS:", ok)
