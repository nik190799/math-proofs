# Changed copies of data.json must be refused by cubic.py and by second.py, the unchanged file must be accepted.
import json, os, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "data.json")) as f: text = f.read()


def table(j, column, value):
    def change(d):
        row = [r for r in d["table"] if r[0] == str(j)][0]
        row[column] = value(row[column])
    return change


def put(*keys):
    def change(d):
        for k in keys[:-2]: d = d[k]
        d[keys[-2]] = keys[-1]
    return change


less = lambda s: "%.6g" % (float(s) * 0.9999)
cases = [("B_2 lowered by 0.01 per cent", table(2, 1, less)), ("B_57 lowered by 0.01 per cent", table(57, 1, less)), ("B_1000000 lowered by 0.01 per cent", table(10**6, 1, less)),
         ("p at j = 20 doubled", table(20, 4, lambda s: str(2 * float(s)))), ("u at j = 100 replaced by 100", table(100, 3, lambda s: "100")),
         ("lambda at R = 170 is 1.3076", put("phi", 0, 3, "1.3076")), ("bound for Phi_2200 is 233.9", put("phi", 8, 4, "233.9")),
         ("lambda in (17) is 6.409", put("weights", "lambda", "6.409")), ("M in (17) is 13600", put("weights", "M", "13600")),
         ("coefficient 154.72", put("rot", "rate", "154.72")), ("240 replaced by 236", put("final", "C", "236"))]
bad = 0
with tempfile.TemporaryDirectory() as folder:
    name = os.path.join(folder, "changed.json")
    for what, change in [("unchanged", None)] + cases:
        d = json.loads(text)
        if change: change(d)
        with open(name, "w") as f: json.dump(d, f)
        for program in ("cubic.py", "second.py"):
            r = subprocess.run([sys.executable, "-B", os.path.join(here, program), name], capture_output=True, text=True)
            last = r.stdout.strip().split("\n")[-1]
            ok = (r.returncode == 0 and last == "CLOSED") if change is None else (r.returncode == 1 and last.startswith("NOT CLOSED:"))
            bad += not ok
            print("%-36s %-10s %s%s" % (what, program, last, "" if ok else "   <-- WRONG"))
if bad or len(cases) != 11:
    print("NOT CLOSED: %d wrong results" % bad)
    sys.exit(1)
print("CLOSED")
