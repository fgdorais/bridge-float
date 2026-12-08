#!/usr/bin/env python3
"""Generate the Float32 files from their Float sources.

`BridgeFloat/Float.lean` and `BridgeFloat/ComplexFloat.lean` are the sources; this script rewrites
them into `BridgeFloat/Float32.lean` and `BridgeFloat/ComplexFloat32.lean`: the type names, the
format `binary64` and the format's constants (exponents of `u`, `η`, the smallest normal number and
the `mulErr` threshold). Names shared by both types are kept: the model namespaces
`Float.Model.UnpackedFloat` and `Float.Model.Format`, `open Float.Model` and the Batteries
modules `Batteries.Data.Float.*`.

Usage: python3 scripts/generate.py [--check]

With --check, nothing is written and the exit code is 1 if a generated file is out of date.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCES = {"Float.lean": "Float32.lean", "ComplexFloat.lean": "ComplexFloat32.lean"}
# Exponents of binary64 and binary32: u = 2 ^ -p, η = 2 ^ (minExponent - 1), the smallest normal
# number, and the threshold above which the rounding error of a product is exact.
CONSTANTS = {"53": "24", "1075": "150", "1022": "126", "969": "102"}
SHARED = ["open Float.Model ", "Float.Model.UnpackedFloat", "Float.Model.Format",
          "Batteries.Data.Float."]
HEADER = "-- This file is generated from BridgeFloat/{src} by scripts/generate.py. Do not edit.\n"


def translate(text: str, src: str) -> str:
    for i, name in enumerate(SHARED):
        text = text.replace(name, f"\0{i}\0")
    text = re.sub(r"\bFloat\b", "Float32", text)
    text = re.sub(r"\bComplexFloat\b", "ComplexFloat32", text)
    text = re.sub(r"\bbinary64\b", "binary32", text)
    text = re.sub(r"(?<![\w.])-(\d+)\b",
                  lambda m: "-" + CONSTANTS.get(m.group(1), m.group(1)), text)
    for i, name in enumerate(SHARED):
        text = text.replace(f"\0{i}\0", name)
    # the header goes right after the copyright comment
    end = text.index("-/\n") + 3
    return text[:end] + HEADER.format(src=src) + text[end:]


def main() -> int:
    check = "--check" in sys.argv[1:]
    stale = False
    for src, dst in SOURCES.items():
        text = translate((ROOT / "BridgeFloat" / src).read_text(), src)
        leftover = re.findall(r"binary64|\bFloat64\b", text)
        if leftover:
            print(f"{dst}: untranslated {sorted(set(leftover))}")
            return 1
        path = ROOT / "BridgeFloat" / dst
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
