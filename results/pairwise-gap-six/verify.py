#!/usr/bin/env python3
"""Verify every certificate and the complete support cover beside this script."""
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
DIRECTORY = Path(__file__).resolve().parent


def load_library(name):
    path = DIRECTORY / (name + ".py")
    if path.is_symlink() or not path.is_file():
        raise ValueError("expected regular library: " + path.name)
    spec = importlib.util.spec_from_file_location("six_" + name, path)
    if spec is None or spec.loader is None:
        raise ValueError("cannot load library: " + path.name)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    if len(sys.argv) != 1:
        raise ValueError("usage: python3 -IB verify.py")
    reader = load_library("reader")
    certificate = load_library("certificate_verify")
    cover = load_library("cover_verify")
    archive = reader.Archive(DIRECTORY)
    result = archive.verify(certificate.Support, cover.verify)
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        sys.exit("FAIL: " + str(error))
    except KeyboardInterrupt:
        sys.exit("FAIL: interrupted")
