# left_out_planted.py WORKDIR: errors planted in the strip functions of certificate.cpp; left_out.py must find boxes that are not contained in the charts named.
# 20 of 23 are noticed. Not noticed: the far curve with 1-t in place of 1+t (it lies beyond L = pi), X2 = .0067, and the C1 form with 1/5 in place of 2/5 (these two lead only to boxes that also lie in the strip along a curve).
import sys,os,subprocess
from fractions import Fraction as F
import left_out as C
W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True); s=C.dump_source(); os.environ['DEP']='7'; seen={}
P=[('strip_curves width .0624->.066',':.0624;\n D a=te',':.066;\n D a=te'),
('strip_curves upper end .332->.334','b<=.332','b<=.334'),
('strip_curves far part from t>=.33','a>=.335','a>=.333'),
('strip_curves sign of the curve near t=1','near(c*inv(I(1)+t),W*(1-b))','near(c*inv(I(1)-t),W*(1-b))'),
('strip_curves 1-b -> 1-a','W*(1-b))','W*(1-a)*1.01)'),
('cone CW .29->.32','CW=.29','CW=.32'),
('X1 .0099->.0106',':.0099,X2',':.0106,X2'),
('X2 .0063->.0067',':.0063;',':.0067;'),
('square .00099->.0011','if(in(x,.00099)&&in(d,.00099))','if(in(x,.0011)&&in(d,.0011))'),
('corner 4.09->4.2','if(t1<=.1023&&t0>0&&x.h<=4.09*t0*.999999','if(t1<=.1023&&t0>0&&x.h<=4.2*t0*.999999'),
('corner t<=.1023->.1033','if(t1<=.1023&&t0>0&&x.h','if(t1<=.1033&&t0>0&&x.h'),
('spot chart cone P2: sign of q','+P*I(.25)*q+d','-P*I(.25)*q+d'),
('spot chart cone P1: 5/12->4/12','small(I(2)*ff-I(5)*P*inv(I(12))*q','small(I(2)*ff-I(4)*P*inv(I(12))*q'),
('chart 16 |v| .00099->.0011','c.h<=.00099&&c.lo()>=-.00099','c.h<=.0011&&c.lo()>=-.0011'),
('chart 16 centre pi/4->.7845','I c=I(l0,l1)-P*I(.25)','I c=I(l0,l1)-I(.784)'),
('C1 form in 121/122: factor .5 lost to .4','I(LS*.5)*U*U*t','I(LS*.4)*U*U*t'),
('C1 form in 0: x*2/5 -> x*1/5','(c==1?x*I(2)*ff-','(c==1?x*I(1)*ff-'),
('C2 form in 0,2: pi/4->pi/5','x*I(2)*th+P*I(.25)*d','x*I(2)*th+P*I(.2)*d'),
('strip 6 .0198->.0205','r.h<=.0198&&r.lo()>=-.0198','r.h<=.0205&&r.lo()>=-.0205'),
('strip 6 formula: x T/2 dropped','-x*tt*I(.5)',''),
('strip 11 .0624->.066 (11 and 112)','l0>=c.h-.0624&&l1<=c.lo()+.0624','l0>=c.h-.066&&l1<=c.lo()+.066'),
('strip 14 4.09->4.2','return t1<=.1023&&x.h<=4.09*t0','return t1<=.1023&&x.h<=4.2*t0'),
('strip 112 curve d/2->d','inv(I(1)-d*I(.5))','inv(I(1)-d)')]
def plant(a,b): assert s.count(a)>=1,a; return C.build(W,s.replace(a,b),'planted')
for n,a,b in P:
    C.RW='.002'; B=plant(a,b)
    if 'chart 16' in n: continue
    print('--',n,flush=True); seen[n]=C.run(B)[1]
# the C2 form needs smaller boxes; chart 16 is tested on a small part about pi/4
for n,a,b in P:
    if n.startswith('C2 form'): C.RW='.0001'; print('--',n,'width .0001',flush=True); os.environ['DEP']='5'; seen[n]=C.run(plant(a,b),[2])[1]
e=C.J[16][7]
for n,a,b in [('chart 16 unchanged','',''),('chart 16 |v| .00099->.0011','c.h<=.00099&&c.lo()>=-.00099','c.h<=.0011&&c.lo()>=-.0011'),('chart 16 centre pi/4->.7845','I c=I(l0,l1)-P*I(.25)','I c=I(l0,l1)-I(.7845)'),('chart 16 T .0099->.0145','t1<=.0099','t1<=.0145')]:
    B=C.build(W,s.replace(a,b) if a else s,'planted')
    r=subprocess.run([B,'0','1','-1','1','.782','.789','0','.0155','7','1e-9','1','1'],env={**os.environ,**{x:str(v) for x,v in e.items()},'STRIPS':'1','RW':'.004'},capture_output=True,text=True)
    bx=[tuple(F(float(x)) for x in l.split()[1:]) for l in r.stdout.split('\n') if l[:4]=='spo ']; seen[n]=sum(not C.check(16,b,set()) for b in bx); print('--',n,'boxes',len(bx),'not contained',seen[n],flush=True)
miss=[n for n in seen if not seen[n]]; print('not noticed:',miss)
ok=set(miss)<={'chart 16 unchanged','strip_curves sign of the curve near t=1','X2 .0063->.0067','C1 form in 0: x*2/5 -> x*1/5'} and 'chart 16 unchanged' in miss
print('RESULT','as expected' if ok else 'NOT AS EXPECTED'); sys.exit(0 if ok else 1)
