#!/bin/bash
# mk_e2e.sh OUT [PLANT]: builds e2e.cpp with a patched copy of edge_search.cpp (VARIANT=1: of edge_search_r.cpp): hooks, together() = true (unless PAIRS=1), and a truthful answer
# (own code in e2e.cpp) in place of the second program of rule VECTOR.  PLANT: name of a planted error of plants.py.
# E2E: another copy of e2e.cpp (used by discs.py).   Run: see run_e2e.sh.
D=$(cd "$(dirname "$0")" && pwd); S="$D/../edge_search.cpp"; [ -n "$VARIANT" ] && S="$D/../edge_search_r.cpp"
python3 -I - "$S" "$1.cpp" "${2:-none}" "$D/plants.py" <<'P' || exit 9
import sys, os
t=open(sys.argv[1]).read(); pl=sys.argv[3]
def r(a,b,n=1):
    global t; assert t.count(a)==n,(t.count(a),a[:80]); t=t.replace(a,b)
exec(open(sys.argv[4]).read())
if os.environ.get('VARIANT'): PL.update(PV)
for a,b in PL[pl]: r(a,b)
def cut(a,b,new):          # replace text from a up to (not including) b
    global t; assert t.count(a)==1,(t.count(a),a); i=t.index(a); j=t.index(b,i); t=t[:i]+new+t[j:]
H='static bool together(Pair &c, const Type &p, const Type &q) {'
r(H,'extern "C" void hook(); struct Cell; extern "C" void hookC(vector<Cell> &);\n'+H+('' if os.environ.get('PAIRS') else '\n  return true;'))
r('  while (true) {\n    CG.resize(G0);','  while (true) { hookC(C);\n    CG.resize(G0);')
r('add_discs(C, st, s, need);\n','add_discs(C, st, s, need); hook();\n')
r('static bool ask() { //','static void o_set(vector<Nogood> &); static bool o_vec(double, const vector<array<double, 2>> &, const vector<int> &); static void hookP(const vector<array<double, 2>> &, double);\nstatic bool ask() { //')
cut('static const bool NOASK = getenv("NOASK") != 0; if (NOASK) return false; if (!TO)','double t = wall(); NASK++;','')
cut('  fprintf(TO, "%zu", STK.size() + 4);','  size_t old = ACT.size(); bool good = false;','')
cut('  for (int z = 0; z < m; z++) {\n    Nogood g; int k; if (fscanf(FROM, "%lf %d", &g.R, &k) != 2) exit(3);\n','  TASK += wall() - t;\n  for (size_t j = old;','  vector<Nogood> rep; o_set(rep); for (auto &g : rep) { size_t o = NGP.size(); add_ng(g, true); while (o < NGP.size()) activate(o++); }\n')
cut('if (!TO) start_server(); double t = wall(); fprintf(TO, "%s\\n", q.c_str());','\n}\n// SIDE: longest','CASK++; if (!o_vec(R, M, v)) { KSAT.insert(q); return false; } Nogood g; g.R = R; for (size_t i = 0; i < v.size(); i++) if (v[i] > 0) g.M.push_back(M[i]), g.v.push_back(v[i]); PNOG += add_ng(g, true); return true;')
r('  int K = M.size(); vector<Bits> b(K); vector<int> ka(K), id; Bits un;','  hookP(M, R); int K = M.size(); vector<Bits> b(K); vector<int> ka(K), id; Bits un;')
if os.environ.get('VARIANT'):   # the position is followed into the box of the partition
    r('            if (!PSUB) { if (PERLAB) TEND','            CURB = b; if (!PSUB) { if (PERLAB) TEND')
    r('static bool part(const Box &b0,','static Box CURB;\nstatic bool part(const Box &b0,')
open(sys.argv[2],'w').write(t)
P
g++ -O2 -march=native -ffp-contract=off -w ${VARIANT:+-DVARIANT} -DSRC="\"$1.cpp\"" -o "$1" "${E2E:-$D/e2e.cpp}"
