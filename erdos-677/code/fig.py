import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt, math
from matplotlib.patches import FancyBboxPatch
INK='#121212'; RED='#e3120b'; SLATE='#2e6f8e'; PALE='#e3ecf0'; GREY='#8a8f94'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':12,'axes.edgecolor':INK,'axes.labelcolor':INK,'text.color':INK,'xtick.color':INK,'ytick.color':INK})
fig=plt.figure(figsize=(16,11.5),dpi=150,facecolor='white')
fig.suptitle('Erdős #677, k = 3: two blocks of 3 consecutive numbers share an LCM only when they overlap',x=0.03,ha='left',fontsize=19,fontweight='bold',y=0.975)
gs=fig.add_gridspec(2,2,hspace=0.32,wspace=0.2,left=0.05,right=0.97,top=0.9,bottom=0.05)

# A: the question on a number line
ax=fig.add_subplot(gs[0,0]); ax.set_title('1. The question',loc='left',fontsize=15,fontweight='bold')
ax.set_xlim(0.3,14.7); ax.set_ylim(-1.1,3.3); ax.axis('off')
def block(y,start,col,label):
    for i in range(3):
        ax.add_patch(FancyBboxPatch((start+i-0.42,y-0.3),0.84,0.6,boxstyle='round,pad=0.02',fc=col,ec=INK,lw=1))
        ax.text(start+i,y,str(start+i),ha='center',va='center',fontsize=13,color='white',fontweight='bold')
    ax.text(start+3.0-0.3,y,label,va='center',fontsize=12.5)
for x in range(1,15): ax.text(x,-0.35,str(x),ha='center',fontsize=9,color=GREY)
ax.plot([0.6,14.4],[-0.15,-0.15],color=GREY,lw=0.8)
block(2.9,3,RED,'lcm = 60'); block(2.1,4,RED,'lcm = 60   overlaps: not allowed')
block(1.1,3,SLATE,'lcm = 60'); block(0.3,7,SLATE,'lcm = 504   disjoint: different')
ax.text(0.4,-0.55,'Is lcm(n+1, n+2, n+3) ≠ lcm(m+1, m+2, m+3) whenever the blocks do not overlap (m ≥ n+3)?',fontsize=11.5,va='top')

# B: two strands
ax=fig.add_subplot(gs[0,1]); ax.set_title('2. The LCMs split into two strands',loc='left',fontsize=15,fontweight='bold')
a=np.arange(1,41); L=np.array([math.lcm(int(t),int(t)+1,int(t)+2) for t in a])
odd=a%2==1
ax.scatter(a[odd],L[odd],s=38,color=SLATE,zorder=3,label='first number odd: lcm = a(a+1)(a+2)')
ax.scatter(a[~odd],L[~odd],s=38,color=GREY,zorder=3,label='first number even: lcm = a(a+1)(a+2) / 2')
t=np.linspace(1,40,300); ax.plot(t,t*(t+1)*(t+2),color=SLATE,lw=1,alpha=.5); ax.plot(t,t*(t+1)*(t+2)/2,color=GREY,lw=1,alpha=.5)
ax.set_yscale('log'); ax.set_xlabel('first number of the block, a'); ax.set_ylabel('lcm (log scale)')
ax.scatter([3,4],[60,60],s=160,facecolors='none',edgecolors=RED,lw=2,zorder=4)
ax.annotate('a = 3 and a = 4 both give 60\n(the only collision; blocks overlap)',xy=(4,60),xytext=(11,14),color=RED,fontsize=11.5,arrowprops=dict(arrowstyle='-',color=RED))
ax.text(23,2.2e2,'A collision needs an odd strand value\nto equal an even strand value:\nb(b+1)(b+2) = 2·a(a+1)(a+2)',fontsize=11.5,bbox=dict(fc=PALE,ec='none',pad=6))
ax.legend(loc='upper left',frameon=False,fontsize=10.5); ax.spines[['top','right']].set_visible(False); ax.grid(axis='y',color='#eee')

# C: the curve
ax=fig.add_subplot(gs[1,0]); ax.set_title('3. The curve x³ − x = 2(y³ − y), with x = b+1, y = a+1',loc='left',fontsize=15,fontweight='bold')
X,Y=np.meshgrid(np.linspace(-7,7,900),np.linspace(-6,6,900))
ax.contour(X,Y,X**3-X-2*(Y**3-Y),levels=[0],colors=[SLATE],linewidths=2)
yy=np.linspace(-6,6,10); ax.plot(2**(1/3)*yy,yy,ls='--',color=GREY,lw=1); ax.text(6.0,4.05,'x = ∛2·y',color=GREY,fontsize=11,rotation=35)
P=[(-5,-4),(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1),(5,4)]
for x,y in P: ax.scatter(x,y,s=50,color=RED if (x,y)==(5,4) else INK,zorder=4)
ax.annotate('(5, 4): a = 3, b = 4\nthe overlapping 60 case',xy=(5,4),xytext=(1.3,4.9),color=RED,fontsize=11.5,arrowprops=dict(arrowstyle='-',color=RED))
ax.text(0.6,-5.7,'All 11 integer points, proven complete.\nOnly (5, 4) has y ≥ 2, i.e. comes from real blocks.',fontsize=11.5,bbox=dict(fc=PALE,ec='none',pad=6))
ax.set_xlim(-7,7); ax.set_ylim(-6,6); ax.set_xlabel('x'); ax.set_ylabel('y'); ax.axhline(0,color='#ddd',lw=.8,zorder=0); ax.axvline(0,color='#ddd',lw=.8,zorder=0)
ax.spines[['top','right']].set_visible(False)

# D: funnel
ax=fig.add_subplot(gs[1,1]); ax.set_title('4. How the proof shrinks the problem',loc='left',fontsize=15,fontweight='bold'); ax.axis('off'); ax.set_xlim(0,10); ax.set_ylim(0,10)
steps=[('Infinitely many pairs of blocks','every n, and every m ≥ n + 3',9.6,SLATE),
       ('One equation: x³ − x = 2(y³ − y)','LCM formula + parity',7.6,SLATE),
       ('8 equations: p³ − 2q³ = ±1, ±2, ±3, ±6','gcd trick: x = dp, y = dq forces p³ − 2q³ | 6',5.6,SLATE),
       ('11 integer points on the curve','PARI certified Thue solver; ±1 matches Conrad',3.6,SLATE),
       ('1 candidate: blocks 3–5 and 4–6','they overlap, so no valid collision exists  ∎',1.6,RED)]
for i,(head,sub,y,col) in enumerate(steps):
    w=9.6-i*1.2; x0=(10-w)/2
    ax.add_patch(FancyBboxPatch((x0,y-1.35),w,1.35,boxstyle='round,pad=0.03,rounding_size=0.15',fc=col,ec='none'))
    ax.text(5,y-0.5,head,ha='center',va='center',color='white',fontsize=12.5,fontweight='bold')
    ax.text(5,y-1.0,sub,ha='center',va='center',color='white',fontsize=10.5)
fig.savefig('../figures/k3-visual.png',facecolor='white')
