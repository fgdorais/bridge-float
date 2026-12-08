#!/usr/bin/env python3
"""Generate BridgeFloat/Float.lean and BridgeFloat/Float32.lean from scripts/Float.lean.in.

Usage: python3 scripts/generate.py [--check]

With --check, nothing is written and the exit code is 1 if a generated file is out of date.
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / "scripts" / "Float.lean.in"
TYPES = {
    "Float": {"@T@": "Float", "@FMT@": "binary64", "@P@": "53", "@ETA@": "1075",
              "@NORM@": "1022", "@MULERR@": "969"},
    "Float32": {"@T@": "Float32", "@FMT@": "binary32", "@P@": "24", "@ETA@": "150",
                "@NORM@": "126", "@MULERR@": "102"},
}


def main() -> int:
    check = "--check" in sys.argv[1:]
    template = TEMPLATE.read_text()
    stale = False
    for name, subst in TYPES.items():
        text = template
        for key, value in subst.items():
            text = text.replace(key, value)
        path = ROOT / "BridgeFloat" / f"{name}.lean"
        if path.exists() and path.read_text() == text:
            continue
        stale = True
        if check:
            print(f"{path.relative_to(ROOT)} is out of date; run scripts/generate.py")
        else:
            path.write_text(text)
    return 1 if check and stale else 0


if __name__ == "__main__":
    sys.exit(main())
