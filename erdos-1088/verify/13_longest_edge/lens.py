# Check of Lemma 36 by subdivision in floating point with padding 1e-12: g = p.q-|q|^2/2 > 0 on W x W outside a small neighbourhood of the two tip pairs. radius^2 = R2.
# The run with radius^2 = 0.36 is a control and must fail.
import sys
from flint import arb,ctx
ctx.prec=80
def run(R2,eps=0.02,maxd=60):
    # symmetric: reflect so q_y<=0
    import math
    from collections import deque
    def lo_sq(a,b): # min x^2 on [a,b]
        return 0.0 if a<=0<=b else min(a*a,b*b)
    pad=1e-12
    s=math.sqrt(R2)
    X=(1-s-1e-9,s+1e-9);Y=(-0.6,0.6)
    st=[(X[0],X[1],Y[0],Y[1],X[0],X[1],Y[0],1e-9)];n=0;bad=[]
    tip=math.sqrt(max(R2-.25,0))
    while st:
        b=st.pop();n+=1
        px0,px1,py0,py1,qx0,qx1,qy0,qy1=b
        if min(lo_sq(px0,px1)+lo_sq(py0,py1),lo_sq(qx0,qx1)+lo_sq(qy0,qy1))>R2+pad:continue
        if max(lo_sq(px0,px1)+lo_sq(py0,py1),lo_sq(1-px1,1-px0)+lo_sq(py0,py1),lo_sq(qx0,qx1)+lo_sq(qy0,qy1),lo_sq(1-qx1,1-qx0)+lo_sq(qy0,qy1))>R2+pad:continue
        # lower bound of g; g linear in p, separately concave in each q coord => min at box corners exactly
        g=min(px*qx-qx*qx/2 for px in(px0,px1) for qx in(qx0,qx1))+min(py*qy-qy*qy/2 for py in(py0,py1) for qy in(qy0,qy1))
        if g>pad: continue
        # within eps of zero pair p=(1/2,tip) q=(1/2,-tip)
        if max(abs(px0-.5),abs(px1-.5),abs(qx0-.5),abs(qx1-.5),abs(py0-tip),abs(py1-tip),abs(qy0+tip),abs(qy1+tip))<eps: continue
        w=[b[1]-b[0],b[3]-b[2],b[5]-b[4],b[7]-b[6]];i=w.index(max(w))
        if w[i]<1e-5: return 'FAILS near',b,n
        m=(b[2*i]+b[2*i+1])/2
        c=list(b);c[2*i+1]=m;d=list(b);d[2*i]=m
        st+= [tuple(c),tuple(d)]
    return 'ok outside eps-ball',n
print('R^2=1/3',run(1/3)); print('PLANT R^2=0.36',run(.36))
