"""h5: why own267.py's control "move" passes on the small certificate (it takes the unit cell 2400 there), and the control repeated with the point that matters.
own267.py raises the added point with the largest SECOND COORDINATE of the cell's first template by 10^-3. (W1) fails only if the height <a, n(phi)> of the raised point then
exceeds lo; at phi = 15 degrees the point with the largest second coordinate needn't be the highest one. This prints the height margin lo - <a, n(phi)> of the added points
(floats, for orientation) and runs the three programs on two damaged one-cell files:
  maxy: own267's own damage (harmless if that point's margin is > 10^-3);   top: the highest point + 10^-3 (must fail in all three).
usage: move_control.py unit.json scratch_folder"""
import json
import math
import subprocess
import sys
from pathlib import Path

HOOP = Path(__file__).resolve().parents[2]
J = json.load(open(sys.argv[1]))
c = next(c for c in J["cells"] if c["m0"] == 2400)
ONE = 2 ** 40
t, lo, hi = c["w"][0]
A = J["templates"][t]["A"]
marg = [lo / ONE - max(p[0] * math.sin(m * math.pi / 28800) + p[1] * math.cos(m * math.pi / 28800) for m in (2400, 2401)) / ONE for p in A]
print("cell 2400, first window: %d added points, least margins lo - height: %s" % (len(A), ["%.6f" % x for x in sorted(marg)[:4]]))
for name, k in (("maxy", max(range(len(A)), key=lambda q: A[q][1])), ("top", marg.index(min(marg)))):
    B = [list(p) for p in A]
    B[k][1] += ONE // 1000
    T = [{"R": J["templates"][w[0]]["R"], "A": B if i == 0 else J["templates"][w[0]]["A"]} for i, w in enumerate(c["w"])]
    f = Path(sys.argv[2]) / ("move_%s.json" % name)
    f.write_text(json.dumps({"unit": 40, "templates": T, "cells": [{"m0": 2400, "m1": 2401, "w": [[i, w[1], w[2]] for i, w in enumerate(c["w"])]}]}))
    print("%s: point %d, margin before %.6f, raised by .001" % (name, k, marg[k]))
    for prog, extra in (("ownreview/own267.py", ["--procs", "1"]), ("e77review/b_ver/verify.py", []), ("e77review/check_sk263.py", ["0", "1"])):
        r = subprocess.run([sys.executable, "-X", "utf8", "-B", str(HOOP / prog), str(f)] + extra, capture_output=True, text=True)
        print("   %s: %s" % (prog, [x[:90] for x in r.stdout.splitlines() if "FAILED" in x or '"fails"' in x]))
