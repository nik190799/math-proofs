# Test of the final count: all_points.cpp with the geometric filters switched off and the joint bound of a pair (axis cluster, other cluster) given by a table FW: only the counting is left
# usage: count_source.py OUT ['old text=>new text' ...] (planted errors)
import sys,os
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','third','all_points.cpp')).read()
def rep(a,b):
    global s; assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
rep('bool compat(const Q&p,const Q&q){','int FW[32][32];\nbool compat(const Q&p,const Q&q){ return true;')
rep('bool farok(const Q&q,int which){','bool farok(const Q&q,int which){ return true;')
rep('const Q*d,int x){ // 4','const Q*d,int x){ return true; // 4')
rep('bool two(const Q&q,const vector<const Q*>&F){','bool two(const Q&q,const vector<const Q*>&F){ return true;')
rep('bool two2(const Q&p,const Q&q,const vector<const Q*>&F){','bool two2(const Q&p,const Q&q,const vector<const Q*>&F){ return true;')
rep('bool okfar(const vector<const Q*>&F0){','bool okfar(const vector<const Q*>&F0){ return true;')
rep('int W=weight(u);','int W=FW[i][j];')
for a,b in [x.split('=>') for x in sys.argv[2:]]: rep(a,b)
open(sys.argv[1],'w').write(s)
