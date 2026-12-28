# discs.py WORKDIR [PLANT ...]: e2e.cpp with a further check: every cell and base point that the program counts in a disc of Lemma 58(d) or of a refuted vector must be in this disc at all
# 32 corners of (box, cell).  Without PLANT: the unchanged program and the planted errors centredisc and centre (cell counted by its centre only).
# (The planted error stale, contents of the discs from another length of the cells, is not noticed: large cells are hardly ever in a disc.)  Last line "RESULT as expected": nothing outside and nothing lost for the unchanged program, something outside for every planted error.
import sys, os, re, subprocess
here=os.path.dirname(os.path.abspath(__file__)); W=sys.argv[1]; os.makedirs(W,exist_ok=True); t=open(here+'/e2e.cpp').read(); a='extern "C" void hook() { '; assert t.count(a)==1
t=t.replace(a,'''static long GN = 0, GB = 0, GP = 0; static double ev5(const A &a, int c) { double z = a.x[0]; for (int i = 0; i < 5; i++) z += (c >> i & 1 ? 1 : -1) * a.x[1 + i]; return z; }
static bool geo(const P &p, double u, double v, double R) { for (int c = 0; c < 32; c++) if (hypot(ev5(p.x, c) - u, ev5(p.y, c) - v) > R) return false; return true; }
static void geoall() { for (size_t k = 0; k < CG.size(); k++) if (CG[k].kind == 3) { int bc = 0; for (int X = 0; X < 4; X++) bc += geo(B[X], CG[k].u, CG[k].v, CG[k].eta); if (BC[k] > bc) GB++; for (int v = 0; v < n; v++) if (IN[k][v >> 6] >> (v & 63) & 1) { GN++; GB += !geo((*DC)[(*DCI)[v]].p, CG[k].u, CG[k].v, CG[k].eta); } }
  set<int> used; for (auto &a : ACT) for (int i : NGP[a.k].id) used.insert(i); for (int di : used) { auto &d = DT[di]; int bc = 0; for (int X = 0; X < 4; X++) bc += geo(B[X], d.M[0], d.M[1], d.R); if (d.base > bc) GB++; for (int v = 0; v < n; v++) if (d.b[v >> 6] >> (v & 63) & 1) { GP++; GB += !geo((*DC)[(*DCI)[v]].p, d.M[0], d.M[1], d.R); } } }
extern "C" void hook() { geoall(); ''')
a='puts("");\n  return bad'; assert t.count(a)==1; t=t.replace(a,'printf("; GEO disc members %ld pool members %ld outside %ld", GN, GP, GB); puts("");\n  return bad')
f=W+'/discs_e2e.cpp'; open(f,'w').write(t); ok=True
for p in sys.argv[2:] or ['none','centredisc','centre']:
    b=W+'/discs_'+p; subprocess.run(['bash',here+'/mk_e2e.sh',b,p],env=dict(os.environ,E2E=f),check=True)
    l=subprocess.run(['sh',here+'/run_e2e.sh',b,'7','25','0','WIDE=1'],capture_output=True,text=True).stdout.strip().split('\n')[-1]
    x=[int(z) for z in re.search(r'boxes (\d+).*?lost (\d+); WRONGLY CLOSED (\d+).*outside (\d+)',l).groups()]; print(p,'boxes %d lost %d wrongly closed %d outside %d'%tuple(x),'|',l[l.index('GEO'):],flush=True)
    ok&=(x[1:]==[0,0,0]) if p=='none' else x[3]>0
print('RESULT as expected' if ok else 'RESULT NOT AS EXPECTED'); sys.exit(not ok)
