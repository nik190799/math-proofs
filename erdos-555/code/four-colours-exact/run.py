#!/usr/bin/env python3
"""Checks the computer part of the page proof-cycles-four-colours-exact-2.md.

    python3 run.py            tests the stored certificates with two programs (about 10 minutes)
    python3 run.py --search   first makes new certificates with search.cpp (about 10 minutes more)

Needed: Python 3.8 or newer with its standard library, and a C++17 compiler. The compiler is
taken from the variable CXX, or it is the first of g++, clang++, c++ that is found.
The exit code is 0 if everything is proved and 1 in every other case.
"""
import hashlib
import io
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
STORE = "certificates.tar.xz"
SHA256 = "ef347d828af80a1efe9e734ab8079ac0e3749790deb9eceb3a91255d3b059f2c"
ROOTS = ["hhhh", "hhh0", "1000", "1h00", "1hh0"]


def stop(message):
    print("NOT PROVED:", message)
    sys.exit(1)


def unpack(folder):
    """Unpacks the stored certificates, if they are complete and unchanged."""
    try:
        with open(os.path.join(HERE, STORE), "rb") as f:
            packed = f.read()
    except OSError:
        stop("the file %s is missing" % STORE)
    if hashlib.sha256(packed).hexdigest() != SHA256:
        stop("the file %s has been altered" % STORE)
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:xz") as tar:
        if tar.getnames() != ROOTS:
            stop("the file %s has the wrong contents" % STORE)
        for root in ROOTS:
            with open(os.path.join(folder, root), "wb") as f:
                f.write(tar.extractfile(root).read())


def build(compiler, source, target, options):
    command = [compiler, "-std=c++17"] + options + ["-o", target, os.path.join(HERE, source)]
    if subprocess.call(command) != 0:
        stop("%s could not be compiled" % source)


def main():
    if sys.argv[1:] not in ([], ["--search"]):
        sys.exit(__doc__)
    sys.stdout.reconfigure(line_buffering=True)
    start = time.time()
    names = [os.environ.get("CXX"), "g++", "clang++", "c++"]
    compiler = next((n for n in names if n and shutil.which(n)), None)
    if compiler is None:
        stop("no C++ compiler was found")
    with tempfile.TemporaryDirectory() as folder:
        if sys.argv[1:]:
            program = os.path.join(folder, "search")
            build(compiler, "search.cpp", program, ["-O3", "-ffast-math", "-march=native"])
            for root in ROOTS:
                print("searching for the certificates of the root", root)
                if subprocess.call([program, root, os.path.join(folder, root)],
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) != 0:
                    stop("the search failed")
        else:
            unpack(folder)
        check = os.path.join(folder, "check")
        build(compiler, "check.cpp", check, ["-O3"])
        print("The two checking programs are running at the same time.")
        logs = [open(os.path.join(folder, "log%d" % i), "w+") for i in range(2)]
        commands = [[check, folder], [sys.executable, os.path.join(HERE, "check2.py"), folder]]
        running = [subprocess.Popen(c, stdout=l, stderr=subprocess.STDOUT)
                   for c, l in zip(commands, logs)]
        codes = [p.wait() for p in running]
        for i, log in enumerate(logs):
            log.seek(0)
            text = log.read().rstrip()
            if "all 5 roots closed, " not in text:
                codes[i] = 1
            print()
            print(text)
            log.close()
    print()
    if codes != [0, 0]:
        stop("a checking program did not accept the certificates")
    print("PROVED (Theorem 2, given the results quoted on the page): every deck of weight 6 for four")
    print("colours is the affine plane of order 3 or one of the paired stars.")
    print("Time: %d seconds." % (time.time() - start))


if __name__ == "__main__":
    main()
