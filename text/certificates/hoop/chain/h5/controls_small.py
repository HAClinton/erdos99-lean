"""h5: controls that must FAIL, on the wide cells of cert_small.json, with verify.py. For 6 cells spread over the file (one list each, at least two windows) and the list's first window:
  high   the added point that is highest at one end of the cell is raised by 2^-20;
  hi     hi + 2^-20;   lo   lo - 2^-20;   site   one removed site is left in place;   wide   the cell is made one unit cell wider on each side.
The undamaged list must pass. usage: controls_small.py cert_small.json scratch_folder"""
import json
import math
import subprocess
import sys
from pathlib import Path

J = json.load(open(sys.argv[1]))
V = Path(__file__).resolve().parents[2] / "e77review" / "b_ver" / "verify.py"
many = [c for c in J["cells"] if len(c["w"]) >= 2 and c["m1"] - c["m0"] >= 8 and c["m0"] > 0 and c["m1"] < 4800]
pick = [many[(2 * k + 1) * len(many) // 12] for k in range(6)]
bad = 0
for c in pick:
    line = []
    for mut in ("none", "high", "hi", "lo", "site", "wide"):
        ts = [json.loads(json.dumps(J["templates"][w[0]])) for w in c["w"]]
        ws = [[k, w[1], w[2]] for k, w in enumerate(c["w"])]
        m0, m1 = c["m0"], c["m1"]
        if mut == "high":
            h = lambda p, m: p[0] * math.sin(m * math.pi / 28800) + p[1] * math.cos(m * math.pi / 28800)
            p = max(ts[0]["A"], key=lambda p: max(h(p, m0), h(p, m1)))
            p[1] += 1 << 20
        if mut == "hi":
            ws[0][2] += 1 << 20
        if mut == "lo":
            ws[0][1] -= 1 << 20
        if mut == "site":
            ts[0]["R"] = [z for z in ts[0]["R"] if z != [0, 0]] if [0, 0] in ts[0]["R"] else ts[0]["R"][1:]
        if mut == "wide":
            m0, m1 = m0 - 1, m1 + 1
        f = Path(sys.argv[2]) / "ctl.json"
        f.write_text(json.dumps({"unit": 40, "templates": ts, "cells": [{"m0": m0, "m1": m1, "w": ws}]}))
        r = subprocess.run([sys.executable, "-X", "utf8", "-B", str(V), str(f)], capture_output=True, text=True)
        n = [x for x in r.stdout.splitlines() if x.startswith("FAILED CHECKS")]
        good = (r.returncode == 0) == (mut == "none")
        bad += not good
        line.append("%s: %s" % (mut, n[0][15:] if n else "exit %d" % r.returncode))
    print("cell %d-%d (%d windows)  %s" % (c["m0"], c["m1"], len(c["w"]), " | ".join(line)))
print("controls that did not behave as they must:", bad)
