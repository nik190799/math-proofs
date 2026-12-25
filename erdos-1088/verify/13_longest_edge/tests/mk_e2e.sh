#!/bin/bash
# mk_e2e.sh OUT [OLD NEW]: patched copy of edge_search.cpp (together() = true, hook after add_discs), env PAIRS=1 keeps the true together(); optional plant OLD -> NEW
S=${SRC:-../edge_search.cpp}; R=.; W=${TMPDIR:-/tmp}
python3 -I - "$S" "$1.cpp" "$2" "$3" <<'P' || exit 9
import sys
t=open(sys.argv[1]).read()
def r(a,b):
    global t; assert t.count(a)==1,(t.count(a),a); t=t.replace(a,b)
import os
if os.environ.get('PAIRS'): r('static bool together(Pair &c, const Type &p, const Type &q) {','extern "C" void hook();\nstatic bool together(Pair &c, const Type &p, const Type &q) {')
else: r('static bool together(Pair &c, const Type &p, const Type &q) {','extern "C" void hook();\nstatic bool together(Pair &c, const Type &p, const Type &q) {\n  return true;')
r('  while (true) {\n#ifdef TEST','  extern "C" void hookC(vector<Cell> &);\n  while (true) { hookC(C);\n#ifdef TEST')
r('add_discs(C, st, s, need);\n','add_discs(C, st, s, need); hook();\n')
if len(sys.argv)>3 and sys.argv[3]: r(sys.argv[3],sys.argv[4])
t=t.replace('  extern "C" void hookC(vector<Cell> &);\n','').replace('extern "C" void hook();','extern "C" void hook(); struct Cell; extern "C" void hookC(vector<Cell> &);',1); open(sys.argv[2],'w').write(t)
P
g++ -O2 -march=native -w -DSRC="\"$1.cpp\"" -o $1 $R/e2e.cpp
