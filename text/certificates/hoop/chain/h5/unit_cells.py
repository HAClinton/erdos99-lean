"""h5: the list file in unit cells (what own267.py and check_sk263.py read): each cell m0..m1 of cert_small.json becomes m1 - m0 cells with the same list. Nothing is recomputed.
usage: unit_cells.py cert_small.json out.json"""
import hashlib
import json
import sys

J = json.load(open(sys.argv[1], encoding="utf-8"))
J["cells"] = [{"m0": m, "m1": m + 1, "w": c["w"]} for c in J["cells"] for m in range(c["m0"], c["m1"])]
b = json.dumps(J, separators=(",", ":")).encode()
open(sys.argv[2], "wb").write(b)
print("%d unit cells, sha256 %s" % (len(J["cells"]), hashlib.sha256(b).hexdigest()))
