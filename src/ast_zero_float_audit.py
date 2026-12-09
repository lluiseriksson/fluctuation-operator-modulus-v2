#!/usr/bin/env python3
"""AST Zero-Float Audit for ARR-2026-1A7WS4SDF0894BPS v2.

Audits src/exact_verify.py and tests/test_exact_verify.py to guarantee:
  - Zero floating-point literals (isinstance(node.value, float))
  - Zero calls to float(), math.*, numpy.*, scipy.*, evalf(), N()
  - Zero imports of math, numpy, scipy, cmath, statistics, mpmath
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "statistics"}
FORBIDDEN_CALLS = {"float", "evalf", "n", "N"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path}:{node.lineno}: floating-point literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"{path}:{node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden method '.{node.func.attr}()'")
    return violations


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    targets = [
        root / "src" / "exact_verify.py",
        root / "tests" / "test_exact_verify.py",
    ]
    all_violations: list[str] = []
    for target in targets:
        if not target.exists():
            all_violations.append(f"Missing target file: {target}")
        else:
            all_violations.extend(audit_file(target))

    if all_violations:
        print("AST ZERO-FLOAT AUDIT FAILED:")
        for v in all_violations:
            print("  -", v)
        return 1

    print(f"AST ZERO-FLOAT AUDIT PASSED: 0 violations across {len(targets)} files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
