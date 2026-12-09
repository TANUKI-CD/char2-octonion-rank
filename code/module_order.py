#!/usr/bin/env python3
"""Print the OctonionRank modules reachable from the given roots, in import order."""
import re, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent / "lean"
pattern = re.compile(r"^import\s+(OctonionRank[\w.]*)", re.M)

def imports(module):
    path = root / (module.replace(".", "/") + ".lean")
    return pattern.findall(path.read_text())

order, state = [], {}
def visit(module):
    if state.get(module) == "done":
        return
    if state.get(module) == "active":
        sys.exit(f"import cycle at {module}")
    state[module] = "active"
    for dep in imports(module):
        visit(dep)
    state[module] = "done"
    order.append(module)

for r in sys.argv[1:] or ["OctonionRank"]:
    visit(r)
for m in order:
    print(m.replace(".", "/"))
