"""Text audit of the files on which OpenAI's formal list bound depends.

Usage: python3 audit_closure.py PATH_TO_openai_math/lean
Starting from OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean, follows the
`import OAI...` lines, strips comments, and searches every file in the closure for
sorry, admit, axiom declarations, native_decide, implemented_by, extern, unsafe,
opaque, skipKernelTC and ofReduceBool. Writes the closure to manylist_closure.json.
This is a text search, not a kernel check.
"""
import json, os, re, sys

root = sys.argv[1] if len(sys.argv) > 1 else "."
start = "OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard"
seen, stack = set(), [start]
while stack:
    m = stack.pop()
    if m in seen:
        continue
    p = os.path.join(root, m.replace(".", "/") + ".lean")
    if not os.path.exists(p):
        continue
    seen.add(m)
    s = open(p, encoding="utf-8").read()
    stack += [i for i in re.findall(r"^import\s+([\w.]+)", s, re.M) if i.startswith("OAI")]

patterns = {
    "sorry": r"\bsorry\b", "admit": r"\badmit\b", "axiom": r"^\s*(private\s+)?axiom\s",
    "native_decide": r"native_decide", "implemented_by": r"implemented_by",
    "extern": r"@\[extern", "unsafe": r"\bunsafe\b", "opaque": r"^\s*opaque\s",
    "skipKernelTC": r"skipKernelTC", "ofReduceBool": r"ofReduceBool",
}

def strip(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)

hits = {k: [] for k in patterns}
lines = 0
for m in sorted(seen):
    p = os.path.join(root, m.replace(".", "/") + ".lean")
    raw = open(p, encoding="utf-8").read()
    lines += raw.count("\n")
    s = strip(raw)
    for k, r in patterns.items():
        if re.search(r, s, re.M):
            hits[k].append(m)
print(f"{len(seen)} modules, {lines} lines")
for k, v in hits.items():
    print(f"{k}: {len(v)}")
json.dump(sorted(seen), open("manylist_closure.json", "w"), indent=0)
