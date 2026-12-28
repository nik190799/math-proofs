# plants.py: the planted errors (text of the program, replacement) used by mk_e2e.sh and planted.py. PL: edge_search.cpp; PV: only edge_search_r.cpp.
PL={
 'tiercap':[('g.cap = 5 + t.t,','g.cap = 4 + t.t,')],
 'D9':[('TQ[3] = {17, 9, 3}','TQ[3] = {9, 9, 3}'),('dfar(lu, lv) / 17 * .9999','dfar(lu, lv) / 9 * .9999')],
 'D3':[('TQ[3] = {17, 9, 3}','TQ[3] = {17, 3, 3}')],
 'centre':[('{ return hi(norm2(p - P{con(M[0]), con(M[1])})) < R * R * .9999; }','{ return norm2(p - P{con(M[0]), con(M[1])}).x[0] < R * R * .9999; }')],
 'centredisc':[('return hi(norm2(p - P{con(g.u), con(g.v)})) < g.eta * g.eta; }','return norm2(p - P{con(g.u), con(g.v)}).x[0] < g.eta * g.eta; }')],
 'basetwice':[('int need = g.v[i] - d.base; if (need > 0)','int need = g.v[i] - 2 * d.base; if (need > 0)')],
 'betatwice':[('ka[i] = max(0, min(capR(M[i], R) - beta[i]','ka[i] = max(0, min(capR(M[i], R) - 2 * beta[i]')],
 'pcapbase':[('for (int X = 0; X < 4; X++) nd -= in_d(B[X], g.M[j], g.R);','for (int X = 0; X < 4; X++) nd -= 2 * in_d(B[X], g.M[j], g.R);')],
 'pcaplow':[('int k = CG.size(); int cur = bound(s, 99); vector<Bits> save(OW, OW + k); Cap g{5, 0, 0, N,','N--; int k = CG.size(); int cur = bound(s, 99); vector<Bits> save(OW, OW + k); Cap g{5, 0, 0, N,')],
 'capR':[('? 5 : 9 * R < D ? 6 : 3 * R < D ? 7 : 99; }','? 4 : 9 * R < D ? 5 : 3 * R < D ? 6 : 99; }')],
 'elimS':[('bool dead = bound(t, need - 1) < need - 1 ||','bool dead = bound(t, need) < need ||')],
 'ngprop':[('if (c > 0) def += c, at = i;','if (c > 1) def += c - 1, at = i;')],
 'dcap':[('Cap g{3, 0, 0, DCAP, 0, 0, ETA};','Cap g{3, 0, 0, DCAP - 1, 0, 0, ETA};')],
 'none':[],'wrongvec':[],'own':[('for (size_t g = 0; g < G; g++) OW[g] = sv[g];\n      give(v);','give(v);')],
 'stale':[('if (z.lev == LEVNO) return z;','if (z.lev >= 0) return z;')],
}
PV={
 'union':[('double R = u.RR.empty() ? u.R : u.RR[i];','double R = u.RR.empty() ? u.R : *max_element(u.RR.begin(), u.RR.end());')],
 'uncentre':[('if (R > 0 && hi(norm2(p - P{con(u.M[i][0]), con(u.M[i][1])})) < R * R * .9999) return true;','if (R > 0 && norm2(p - P{con(u.M[i][0]), con(u.M[i][1])}).x[0] < R * R * .9999) return true;')],
 'basetwo':[('BC[k] += in_union(B[X], q);','BC[k] += 2 * in_union(B[X], q);')],
 'ybox':[('y.a[2 * pv[p]] -= z; y.a[2 * pv[p] + 1] += z;','')],
 'slice':[('if (nopos(o, f, w)) { b = r;','if (nopos(o, f, w)) { b = o;')],
 'dropf':[('if (!part(b, f, need, seconds, 0)) return false;','if (f[2] == 2 && f[3] == 2 && f[4] == 1) continue; if (!part(b, f, need, seconds, 0)) return false;')],
 'half1':[('return part(c, f, need, seconds, dep + 1) && part(e, f, need, seconds, dep + 1);','return part(c, f, need, seconds, dep + 1);')],
 'crmid':[('CR[0] = b.a[0] / ONE, CR[1]','CR[0] = (b.a[0] * .3 + b.a[1] * .7) / ONE, CR[1]')],
 'zslack':[('static inline bool zero(const A &a) { return fabs(a.x[0]) <= rad(a) + PAD; }','static inline bool zero(const A &a) { return fabs(a.x[0]) <= .5 * rad(a) + PAD; }')],
}
UNIT={'elimS':PL['elimS'],'own':PL['own'],'optown':[('OW[g][i] = IN[g][i] & r[i], r[i] &= ~IN[g][i];','OW[g][i] = IN[g][i] & r[i], r[i] &= ~(IN[g][i] | IN[g][i] << 1);')]}   # edge_search.cpp -DUNIT
GEOT={'ybox':PV['ybox'],'slice':PV['slice']}   # edge_search_r.cpp -DGEOT
