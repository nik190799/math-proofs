import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt, math
from matplotlib.patches import FancyBboxPatch
INK='#121212'; RED='#e3120b'; SLATE='#2e6f8e'; PALE='#e3ecf0'; GREY='#8a8f94'; AMB='#d98c00'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':12,'axes.edgecolor':INK,'text.color':INK})
fig=plt.figure(figsize=(16,11.5),dpi=150,facecolor='white')
fig.suptitle('Erdős #677, k = 4: the setup (not yet proved here)',x=0.03,ha='left',fontsize=19,fontweight='bold',y=0.975)
gs=fig.add_gridspec(2,2,hspace=0.32,wspace=0.2,left=0.05,right=0.97,top=0.9,bottom=0.05)

# 1 question
ax=fig.add_subplot(gs[0,0]); ax.set_title('1. The question for blocks of 4',loc='left',fontsize=15,fontweight='bold')
ax.set_xlim(0.3,14.7); ax.set_ylim(-1.1,3.3); ax.axis('off')
def block(y,start,col,label):
    for i in range(4):
        ax.add_patch(FancyBboxPatch((start+i-0.42,y-0.3),0.84,0.6,boxstyle='round,pad=0.02',fc=col,ec=INK,lw=1))
        ax.text(start+i,y,str(start+i),ha='center',va='center',fontsize=13,color='white',fontweight='bold')
    ax.text(start+4-0.3,y,label,va='center',fontsize=12.5)
for x in range(1,15): ax.text(x,-0.35,str(x),ha='center',fontsize=9,color=GREY)
ax.plot([0.6,14.4],[-0.15,-0.15],color=GREY,lw=0.8)
block(2.9,2,RED,'lcm = 60'); block(2.1,3,RED,'lcm = 60   overlaps: not allowed')
block(1.1,2,SLATE,'lcm = 60'); block(0.3,6,SLATE,'lcm = 2520   disjoint: different')
ax.text(0.4,-0.55,'Is lcm(n+1, …, n+4) ≠ lcm(m+1, …, m+4) whenever m ≥ n+4?\nSearch of every block starting below 3,000,000: only collision is 2–5 vs 3–6.',fontsize=11.5,va='top')

# 2 strands
ax=fig.add_subplot(gs[0,1]); ax.set_title('2. Again two strands, now a factor of 3 apart',loc='left',fontsize=15,fontweight='bold')
a=np.arange(1,41); L=np.array([math.lcm(int(t),int(t)+1,int(t)+2,int(t)+3) for t in a]); m3=a%3==0
ax.scatter(a[~m3],L[~m3],s=38,color=SLATE,zorder=3,label='a not a multiple of 3: lcm = a(a+1)(a+2)(a+3) / 2')
ax.scatter(a[m3],L[m3],s=38,color=GREY,zorder=3,label='a a multiple of 3: lcm = a(a+1)(a+2)(a+3) / 6')
t=np.linspace(1,40,300); P=t*(t+1)*(t+2)*(t+3); ax.plot(t,P/2,color=SLATE,lw=1,alpha=.5); ax.plot(t,P/6,color=GREY,lw=1,alpha=.5)
ax.set_yscale('log'); ax.set_xlabel('first number of the block, a'); ax.set_ylabel('lcm (log scale)')
ax.scatter([2,3],[60,60],s=160,facecolors='none',edgecolors=RED,lw=2,zorder=4)
ax.annotate('a = 2 and a = 3 both give 60\n(blocks overlap)',xy=(3,60),xytext=(10,12),color=RED,fontsize=11.5,arrowprops=dict(arrowstyle='-',color=RED))
ax.text(21,3e2,'A collision needs b a multiple of 3,\na not, and\nP(b) = 3·P(a),  P(t) = t(t+1)(t+2)(t+3)',fontsize=11.5,bbox=dict(fc=PALE,ec='none',pad=6))
ax.legend(loc='upper left',frameon=False,fontsize=10.5); ax.spines[['top','right']].set_visible(False); ax.grid(axis='y',color='#eee')

# 3 Pell ladder
ax=fig.add_subplot(gs[1,0]); ax.set_title('3. It becomes a Pell equation with a sieve on top',loc='left',fontsize=15,fontweight='bold')
U,V=1,1; rows=[]
for i in range(12):
    f=[]
    for W in (U,V):
        r=math.isqrt(4*W+5); f.append((r*r==4*W+5,(r-3)//2))
    rows.append((U,V,f)); U,V=2*U+3*V,U+2*V
for i,(u,v,f) in enumerate(rows):
    both=f[0][0] and f[1][0]
    b,aa=f[0][1],f[1][1]
    real= both and b>=1 and aa>=1
    strand= real and b%3==0 and aa%3!=0
    col=RED if strand else (AMB if real else GREY)
    ax.scatter(i,math.log10(u),s=90 if real else 40,color=col,zorder=3)
    if real:
        lab=f'U={u}: b={b}, a={aa}\n'+('right strands, but blocks overlap' if strand else 'P(b)=3P(a) but wrong strands')
        ax.annotate(lab,xy=(i,math.log10(u)),xytext=(i+2.2,math.log10(u)-0.6),color=col,fontsize=10.5,arrowprops=dict(arrowstyle='-',color=col))
ax.set_xlabel('n-th solution of U² − 3V² = −2  (each is (2+√3)× the last)'); ax.set_ylabel('log₁₀ U')
ax.spines[['top','right']].set_visible(False)
ax.text(-0.3,6.6,'U = b² + 3b + 1,  V = a² + 3a + 1\nturns P(b) = 3P(a) into U² − 3V² = −2.\nPell has infinitely many solutions; we need\nU and V both of that special form (4U+5 and\n4V+5 perfect squares). Grey dots fail that.',fontsize=11,va='top',bbox=dict(fc=PALE,ec='none',pad=6))
ax.set_xlim(-0.5,11.5)

# 4 status
ax=fig.add_subplot(gs[1,1]); ax.set_title('4. Where k = 4 stands for us',loc='left',fontsize=15,fontweight='bold'); ax.axis('off'); ax.set_xlim(0,10); ax.set_ylim(0,10)
items=[('Checked','LCM formula: /2 or /6 depending on a mod 3 (proof + computer)',SLATE),
       ('Checked','Reduction to the Pell equation U² − 3V² = −2 (algebra + computer)',SLATE),
       ('Checked','No non-overlapping collision for blocks starting below 3,000,000',SLATE),
       ('Not done','Proof that no later Pell solution passes the sieve',AMB),
       ('Unverified','Fan site says k = 4 is closed and cites an unnamed 1975 paper',RED)]
for i,(tag,txt,col) in enumerate(items):
    y=9.0-i*1.85
    ax.add_patch(FancyBboxPatch((0.1,y-0.6),2.1,1.2,boxstyle='round,pad=0.03,rounding_size=0.15',fc=col,ec='none'))
    ax.text(1.15,y,tag,ha='center',va='center',color='white',fontsize=12.5,fontweight='bold')
    ax.text(2.5,y,txt,va='center',fontsize=11.5,wrap=True)
fig.savefig('../figures/k4-visual.png',facecolor='white')
