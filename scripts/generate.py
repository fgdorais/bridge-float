#!/usr/bin/env python3
"""Generate the Float32 files from their Float sources.

`BridgeFloat/Float.lean`, `BridgeFloat/Scalar.lean` and `BridgeFloat/ComplexFloat.lean` are the
sources; this script rewrites them into `BridgeFloat/Float32.lean`, `BridgeFloat/Scalar32.lean`
and `BridgeFloat/ComplexFloat32.lean`: the type names, the format `binary64`, the bit-pattern type
`UInt64` and the format's constants (see `CONSTANTS`). Names shared by both types are kept: the
model namespaces `Float.Model.UnpackedFloat` and `Float.Model.Format`, `open Float.Model` and the
Batteries modules `Batteries.Data.Float.*`.

Usage: python3 scripts/generate.py [--check]

With --check, nothing is written and the exit code is 1 if a generated file is out of date.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCES = {"Float.lean": "Float32.lean", "Scalar.lean": "Scalar32.lean",
           "ComplexFloat.lean": "ComplexFloat32.lean", "Sum.lean": "Sum32.lean",
           "ComplexSum.lean": "ComplexSum32.lean", "Axpy.lean": "Axpy32.lean",
           "Gemv.lean": "Gemv32.lean",
           "ComplexGemv.lean": "ComplexGemv32.lean",
           "Gemm.lean": "Gemm32.lean", "ComplexGemm.lean": "ComplexGemm32.lean",
           "Trsv.lean": "Trsv32.lean",
           "ComplexTrsv.lean": "ComplexTrsv32.lean",
           "Trsm.lean": "Trsm32.lean", "ComplexTrsm.lean": "ComplexTrsm32.lean"}
# Constants of binary64 and binary32, as integer literals:
# * the precision p (u = 2 ^ -p), the stored mantissa bits p - 1, and p + 1;
# * η = 2 ^ (minExponent - 1), the smallest subnormal and normal numbers, 2 ^ (minExponent - 6);
# * the exponent bias, the largest exponent + 1 (floats are below 2 ^ 1024), the largest biased
#   exponent of a finite float, the exponent field width and mask;
# * the threshold above which the rounding error of a product is exact (also the first scaling
#   step of `ldexp`), and the bias of `exponent?` for subnormal numbers (1023 + 54).
CONSTANTS = {"53": "24", "52": "23", "54": "25",
             "1075": "150", "1074": "149", "1022": "126", "1080": "155",
             "1023": "127", "1024": "128", "2046": "254", "11": "8", "0x7FF": "0xFF",
             "969": "102", "1077": "152", "509": "61", "510": "62", "559": "82", "562": "85", "563": "86",
             "1018": "122", "1500": "200",
             "500": "50", "507": "59", "600": "90"}
SHARED = ["open Float.Model ", "Float.Model.UnpackedFloat", "Float.Model.Format",
          "Batteries.Data.Float."]
HEADER = "-- This file is generated from BridgeFloat/{src} by scripts/generate.py. Do not edit.\n"


def translate(text: str, src: str) -> str:
    for i, name in enumerate(SHARED):
        text = text.replace(name, f"\0{i}\0")
    text = re.sub(r"\bFloat\b", "Float32", text)
    text = re.sub(r"\bComplexFloat\b", "ComplexFloat32", text)
    text = re.sub(r"\bnorm1ComplexFloat\b", "norm1ComplexFloat32", text)
    text = re.sub(r"\bBridgeFloat\.Scalar\b", "BridgeFloat.Scalar32", text)
    text = re.sub(r"\bBridgeFloat\.Sum\b", "BridgeFloat.Sum32", text)
    text = re.sub(r"\bBridgeFloat\.ComplexSum\b", "BridgeFloat.ComplexSum32", text)
    text = re.sub(r"\bBridgeFloat\.Axpy\b", "BridgeFloat.Axpy32", text)
    text = re.sub(r"\bBridgeFloat\.(Gemv|ComplexGemv|Gemm|Trsv|Trsm|ComplexTrsv|ComplexTrsm)\b",
                  r"BridgeFloat.\g<1>32", text)
    text = re.sub(r"\bbinary64\b", "binary32", text)
    text = re.sub(r"\bUInt64\b", "UInt32", text).replace("toUInt64", "toUInt32")
    text = re.sub(r"(?<![\w.])(0x[0-9A-F]+|\d+)\b",
                  lambda m: CONSTANTS.get(m.group(1), m.group(1)), text)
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
