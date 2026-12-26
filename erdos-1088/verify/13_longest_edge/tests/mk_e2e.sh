#!/bin/bash
# mk_e2e.sh OUT [OLD NEW]: end-to-end control of edge_search.cpp on artificial point sets that obey exactly the rules (patched copy: hooks; together() = true
# unless PAIRS=1); optional planted error: text OLD -> NEW in the program, or PLANT=number.   Run: ORDER=4-96u SPT=1 FILTER=1 OUT SEED BOXES 0
D=$(cd "$(dirname "$0")" && pwd)
python3 -I - "$D/../edge_search.cpp" "$1.cpp" "$2" "$3" <<'P' || exit 9
import sys, os
t = open(sys.argv[1]).read()
def r(a, b):
    global t; assert t.count(a) == 1, (t.count(a), a); t = t.replace(a, b)
if len(sys.argv) > 3 and sys.argv[3]: r(sys.argv[3], sys.argv[4])
H = 'static bool together(Pair &c, const Type &p, const Type &q) {'
r(H, 'extern "C" void hook(); struct Cell; extern "C" void hookC(vector<Cell> &);\n' + H + ('' if os.environ.get('PAIRS') else '\n  return true;'))
r('  while (true) {\n    CG.resize(G0);', '  while (true) { hookC(C);\n    CG.resize(G0);')
r('add_discs(C, st, s, need);\n', 'add_discs(C, st, s, need); hook();\n')
open(sys.argv[2], 'w').write(t)
P
g++ -O2 -march=native -w ${PLANT:+-DPLANT=$PLANT} -DSRC="\"$1.cpp\"" -o "$1" "$D/e2e.cpp"
