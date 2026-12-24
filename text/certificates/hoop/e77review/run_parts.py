"""Runs one of sk263's scripts in parts, at most 5 at once, and prints every part's line.  run_parts.py <parts> <script> <args with {i} and {n}>"""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor

n, script, args = int(sys.argv[1]), sys.argv[2], sys.argv[3:]


def one(i):
    a = [x.replace("{i}", str(i)).replace("{n}", str(n)) for x in args]
    r = subprocess.run([sys.executable, "-X", "utf8", "-B", script, *a], capture_output=True, text=True)
    return r.stdout.strip() + (f"\nEXIT {r.returncode} {r.stderr[-800:]}" if r.returncode else "")


with ThreadPoolExecutor(5) as ex:
    for line in ex.map(one, range(n)):
        print(line, flush=True)
