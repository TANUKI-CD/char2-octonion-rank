#!/usr/bin/env python3
"""Regenerate the umbrella module and the checker's module list from the Lean sources.

The umbrella `lean/OctonionRank.lean` imports every module under `lean/OctonionRank/`, so a full
check of the umbrella checks every module. The list in `code/check_lean.sh` is the import order.
"""
import re, subprocess, sys
from pathlib import Path

repo = Path(__file__).resolve().parent.parent
lean = repo / "lean"
modules = sorted(
    (str(p.relative_to(lean).with_suffix("")).replace("/", ".")
     for p in (lean / "OctonionRank").rglob("*.lean")),
    key=lambda m: (m.startswith("OctonionRank.BorderRank."), m))
(lean / "OctonionRank.lean").write_text("".join(f"import {m}\n" for m in modules))

order = subprocess.run([sys.executable, str(repo / "code/module_order.py"), "OctonionRank"],
                       check=True, capture_output=True, text=True).stdout.split()
script = repo / "code/check_lean.sh"
text = script.read_text()
start = text.index("for module in \\\n") + len("for module in \\\n")
end = text.index("; do\n", start)
body = "".join(f"  {m} \\\n" for m in order).rstrip(" \\\n")
text = text[:start] + body + text[end:]
script.write_text(text)
print(f"{len(modules)} modules registered; checker order has {len(order)} entries")
