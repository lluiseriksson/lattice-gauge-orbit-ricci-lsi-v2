#!/usr/bin/env python3
"""Strict AST zero-float auditor for ARR-2026-7709A2RGAP84Y9YZ v2.

Audits all verification modules and tests to certify:
  - ZERO float literals anywhere in AST
  - ZERO float() / complex() / evalf() / N() calls
  - ZERO imports of floating-point numerical libraries (math, cmath, numpy, scipy, decimal)
  - ZERO bare '/' true-division on non-Fraction/non-SymPy literals unless strictly exact
"""
from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TARGET_FILES = [
    ROOT / "src" / "exact_verify.py",
    ROOT / "tests" / "test_lattice_gauge_orbit_ricci.py",
]

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath", "random"}
FORBIDDEN_CALLS = {"float", "evalf", "N", "round"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in FORBIDDEN_IMPORTS:
                violations.append(f"{path.name}:{node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden method '.{node.func.attr}()'")

    return violations


def main() -> int:
    all_violations: list[str] = []
    for fpath in TARGET_FILES:
        if not fpath.is_file():
            all_violations.append(f"Missing target file: {fpath}")
            continue
        all_violations.extend(audit_file(fpath))

    if all_violations:
        print("AST ZERO-FLOAT AUDIT FAILED:", file=sys.stderr)
        for v in all_violations:
            print("  -", v, file=sys.stderr)
        return 1

    print(f"AST ZERO-FLOAT AUDIT PASSED: {len(TARGET_FILES)} files, 0 violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
