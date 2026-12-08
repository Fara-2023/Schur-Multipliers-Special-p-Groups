#!/usr/bin/env python3
"""Run the notebook's Python code cells in order without Jupyter."""
import argparse
import json
import os
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--mode", choices=("full", "quick"), default="full")
args = parser.parse_args()
os.environ["SCHUR_MODE"] = args.mode
os.chdir(root)
nb = json.loads((root / "Schur_7_GAP_Run_All.ipynb").read_text(encoding="utf-8"))
namespace = {"__name__": "__main__"}
for i, cell in enumerate(nb["cells"]):
    if cell["cell_type"] == "code":
        print(f"\n--- Notebook cell {i} ---", flush=True)
        exec(compile("".join(cell["source"]), f"notebook-cell-{i}", "exec"), namespace)
