#!/usr/bin/env python3
"""
Strict AST & Hygiene Auditor for C_104a Dual Verifiers (verify_c104a_v1.py & verify_c104a_v2.py).
Checks:
  1. Zero float literals (ast.Constant with isinstance(..., float)).
  2. Zero ast.Div (/) operators in either verifier (only exact integer // or exact rational helpers).
  3. Zero assert statements (so -O cannot strip any check).
  4. Zero forbidden imports (math, cmath, decimal, numpy, scipy, mpmath, ctypes, subprocess, os).
  5. V2 has ZERO import of fractions (100% independent pure integer implementation).
  6. Zero forbidden builtins/calls (float, eval, exec, compile, __import__, complex).
  7. Zero shared function/class definition names between V1 and V2 outside main().
  8. All authored repo files are LF-only (0 CR bytes), 0 em dashes, 0 en dashes, 0 IP leaks.
"""

import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
V1_PATH = ROOT / "verify_c104a_v1.py"
V2_PATH = ROOT / "verify_c104a_v2.py"

FORBIDDEN_MODS = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "ctypes", "subprocess", "os", "sympy"}
FORBIDDEN_CALLS = {"float", "complex", "eval", "exec", "compile", "__import__"}
FORBIDDEN_LEAKS = ["opal", "bespokeworks", "hospitality", "c:\\users\\", "girodev", "foundry-os"]


def audit_script(path, forbid_fractions=False):
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    defs = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            defs.add(node.name)
        elif isinstance(node, ast.ClassDef):
            defs.add(node.name)
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise SystemExit(f"AST_FAIL {path.name}: float literal {node.value} at line {node.lineno}")
        elif isinstance(node, ast.Div):
            raise SystemExit(f"AST_FAIL {path.name}: ast.Div (/) operator found")
        elif isinstance(node, ast.Assert):
            raise SystemExit(f"AST_FAIL {path.name}: assert statement at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name.split(".")[0]
                if mod in FORBIDDEN_MODS or (forbid_fractions and mod == "fractions"):
                    raise SystemExit(f"AST_FAIL {path.name}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            mod = node.module.split(".")[0]
            if mod in FORBIDDEN_MODS or (forbid_fractions and mod == "fractions"):
                raise SystemExit(f"AST_FAIL {path.name}: forbidden import from {node.module}")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_CALLS:
            raise SystemExit(f"AST_FAIL {path.name}: forbidden reference {node.id} at line {node.lineno}")
    return defs


def audit_hygiene():
    files = sorted(p for p in ROOT.iterdir() if p.is_file() and not p.name.startswith("."))
    for p in files:
        raw = p.read_bytes()
        if b"\r" in raw:
            raise SystemExit(f"HYGIENE_FAIL {p.name}: CR byte found (must be LF-only)")
        txt = raw.decode("utf-8")
        if "\u2014" in txt:
            raise SystemExit(f"HYGIENE_FAIL {p.name}: em dash found")
        if "\u2013" in txt:
            raise SystemExit(f"HYGIENE_FAIL {p.name}: en dash found")
        low = txt.lower()
        if p.name != "audit_verifiers_ast.py":
            for leak in FORBIDDEN_LEAKS:
                if leak in low:
                    raise SystemExit(f"HYGIENE_FAIL {p.name}: forbidden leak string '{leak}'")
    return len(files)


def main():
    d1 = audit_script(V1_PATH, forbid_fractions=False)
    d2 = audit_script(V2_PATH, forbid_fractions=True)
    shared = (d1 & d2) - {"main"}
    if shared:
        raise SystemExit(f"AST_FAIL: shared defs outside main: {sorted(shared)}")
    n_files = audit_hygiene()
    print(f"AST_AUDIT_PASS | V1_defs={len(d1)} | V2_defs={len(d2)} | shared_non_main=0 | V2_fractions=0 | floats=0 | ast_Div=0 | asserts=0 | files_hygiene={n_files} (CR=0, em=0, en=0, leaks=0)")


if __name__ == "__main__":
    main()
