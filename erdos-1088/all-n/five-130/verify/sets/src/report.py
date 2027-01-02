# report.py model LOGS SET : checks the logs N, E, L, S of the set and writes LOGS/M.SET, the list of possible near and far types with their caps (input of given.py)
# report.py check LOGS SET : checks that every step is complete and prints the count. exit 1 if anything is open.
import subprocess,os,re,sys,json
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
D=os.path.dirname(os.path.abspath(__file__));MODE,O=sys.argv[1:3];SETS=sys.argv[3:]
sys.path.insert(0,D);import near,cones
bad=False
def vcaps(a):
    o=subprocess.run([sys.executable,D+"/lines.py",*map(str,a)],capture_output=True,text=True).stdout.split("CAPL=")[1].strip()
    return {int(x.split(":")[0]):int(x.split(":")[1]) for x in o.split(",")}
for s in SETS:
    a=[int(c) for c in s];A=[F(x) for x in a];w=a[4];sym=all(a[i]+a[4-i]==w for i in range(5));rd=lambda f:open(f).read().split('\n')[:-1] if os.path.exists(f) else []
    why=[];nm=",".join(map(str,a));st=near.strongs(A)
    # N: every unit of plane.cpp present (list rebuilt here), open cells only in D(m), m half integer
    U=set()
    for k in range(5):
        sd=w/8*2**k;o=w*2**k;n=16
        for i in range(n):
            for j in range(8):
                x=-o+i*sd;y=j*sd
                if k and max(max(-x,x+sd),y+sd)<=o/2:continue
                if sym and x<0:continue
                U.add("%g,%g,%g"%(w/2+x,y,sd))
    N={l.split()[1]:int(re.search(r"left (\d+)",l).group(1)) for l in rd(f"{O}/N.{s}") if l[:2]=="U "};cells=defaultdict(int);H=set();ONE=set();out=0
    for l in rd(f"{O}/N.{s}.cells"):
        x=l.split();cells[x[0]]+=1;x=[float(t) for t in x[1:]];m=round(x[0]+x[1]);r2=max((t-m/2)**2+x[3]**2 for t in x[:2])
        if F(m,2) in st and r2<1/64-1e-9:continue
        if r2<1/64-1e-9:(ONE if near.onecircle(A,F(m,2)) else H).add(1000+m)
        else:out+=1   # stays in the count of special.cpp as a nonspecial cell
    if sym:ONE|={2000+2*w-c for c in ONE};Hm={2000+2*w-c for c in H}-H   # mirror images (charts are needed on one side only)
    else:Hm=set()
    mis=[u for u in U if u not in N];nc=[u for u in U if u in N and N[u]!=cells[u]]
    if mis:why.append(f"N: {len(mis)} of {len(U)} units missing")
    if nc:why.append(f"N: {len(nc)} units whose open cells are not listed")
    # L
    L=defaultdict(dict)
    for l in rd(f"{O}/L.{s}"):
        k=l.split();c=k[0].split(';')
        if c[0]==nm:L[int(c[1]),c[2]][int(c[3])]=(k[1],int((re.search(r"tongue (\d+)",l) or [0,0])[1]),int((re.search(r"cone (\d+)",l) or [0,0])[1]),int((re.search(r"disc (\d+)",l) or [0,0])[1]))
    UN={}   # m in A -> units (sectors of angle pi/32 at m) whose part in D(m) is left out by the charts; counted by Lemma 6
    ms=[];caps=0;cone_used=0;tot=clo=0
    hand=0;Lc=defaultdict(int)   # boxes left open in the charts about points of A: cells in the count of special.cpp ("boxes left open by the charts")
    for l in rd(f"{O}/L.{s}.cells"):Lc[l.split()[0]]+=1
    lf={l.split()[0]:int(re.search(r"left (\d+)",l).group(1)) for l in rd(f"{O}/L.{s}")}
    for c in [0,1,2,3,4]+sorted(H)+[5]:
        s2="0.25" if c<5 else "0.25" if c>5 else "%g"%(1/(32*w));m=A[c] if c<5 else F(c-1000,2);n=16 if sym and (c==5 or 2*m==w) else 32
        q=L.get((c,s2),{});ho=[i for i in range(n) if c<5 and q.get(i,("",))[0]=="open" and 0<lf[f"{nm};{c};{s2};{i}"]<=100 and lf[f"{nm};{c};{s2};{i}"]==Lc[f"{nm};{c};{s2};{i}"]];hand+=sum(Lc[f"{nm};{c};{s2};{i}"] for i in ho);ok=sum(q.get(i,("",))[0]=="closed" or i in ho for i in range(n));tot+=n;clo+=ok
        if ok<n:why.append(f"L: chart {c}: {ok}/{n}")
        if any(v[3] for v in q.values()):
            if c>4 or not near.disccap(A,m):why.append(f"L: chart {c}: disc left out without Lemma 6")
            else:UN[m]=sorted({x for u,v in q.items() if v[3] for x in ((u,31-u) if n==16 else (u,))})
        if c!=5 and any(v[1] for v in q.values()):ms+=[m]+([w-m] if sym and c>5 else [])
        if c==5:
            for v in q.values():cone_used|=v[2]
    if sym:cone_used|=(8 if cone_used&2 else 0)|(16 if cone_used&1 else 0)|(64 if cone_used&32 else 0)
    ms+=[F(c-1000,2) for c in ONE]   # Lemma 6: no chart needed
    # E: all circle ends that are not of Lemma 1
    E={}
    for l in rd(f"{O}/E.{s}"):
        k=l.split();c=k[0].split(';')
        if c[0]==nm:E[c[1]+";"+c[2]]=k[1]
    WC={(F(x),F(y)) for x,y in re.findall(r"wall: circle c (\S+) r (\d+)","\n".join(rd(f"{O}/S.{s}")))};wide=[]
    ends=[];n3=0;closed=set()
    for t in A:
        for r in {abs(x-y) for x in A for y in A if x!=y}:
            for e in (1,-1):
                m=t+e*r
                z=E.get(f"circle{t},{r};{'right' if e>0 else 'left'}")
                if z=='closed':closed.add((m,t))
                if m in st:continue
                if z=="open" and (t,r) in WC:z="end3";wide.append((m,t))   # circle paid as a whole / cut into pieces down to distance 1/16: Lemma 3 there
                if z not in("closed","end3"):why.append(f"E: circle {t},{r} end {m}: {z}")
                if z=="end3":
                    n3+=1;g=m in A and any(len({abs(x-m),abs(y-m),abs(x-y)})==3 for x in A for y in A if len({x,y,m,t})==4);ends.append((m,t,2 if g else 4))
    # far
    far=0;cp=None
    if cone_used and cones.total(a,cone_used) is None:why.append("F: no cone caps")
    S="\n".join(rd(f"{O}/S.{s}"));b=None;X="\n".join(rd(f"{O}/X.{s}"))   # X: log of elim.cpp (further rounds), otherwise the count of round 1 of special.cpp
    if not S.startswith("A "+" ".join(s)):why.append("S: not run")
    if hand and not re.search(rf"boxes left open by the charts: {hand}$",S,re.M):why.append("S: boxes left open by the charts are not in the count")
    if S and (not re.search(r"\(cost (\d+)\)",S) or int(re.search(r"\(cost (\d+)\)",S).group(1))):why.append("S: ends missing")
    # lines: PAID in special.cpp, or both ends run (l: at c, inf: far out)
    paid={F(x) for x in re.findall(r"PAID LINE (\S+)",S)};Ls=[];V={};CAPL=vcaps(a)
    for c in {(x+y)/2 for x,y in combinations(A,2)}:
        if c in paid:continue
        g=f"line{float(c):g},0;";zl,zi=E.get(g+"l"),E.get(g+"inf")
        if c not in st and zl not in("closed","end3") or zi not in("closed","end3"):why.append(f"E: line {c}: {zl} {zi}")
        if zl=="end3" and c not in st:Ls.append(c)
        if zi=="end3":V[c]=CAPL[int(2*c)]
    q=lambda x:str(F(x));mod=dict(A=[q(x) for x in A],Ts=[q(m) for m in sorted(set(ms)|set(A)|{F(c-1000,2) for c in H|Hm|ONE})],Es=[[q(m),q(c),k] for m,c,k in ends],Ls=sorted(q(c) for c in Ls),far=cones.total(a,127) or 0 if a!=[0,1,2,3,4] else cones.fams01234(a),V=sorted([q(c),k] for c,k in V.items()),closed=sorted([q(m),q(c)] for m,c in closed),wide=sorted([q(m),q(c)] for m,c in wide),units=sorted([q(m),u] for m,u in UN.items()))
    if not near.fact0(A):why.append("Fact 0")
    if a==[0,1,2,3,4] and not near.lemma8():why.append("Lemma 8")
    if MODE=="model":
        json.dump(mod,open(f"{O}/M.{s}","w"));print(s,"model written" if not why else "OPEN: "+"; ".join(why[:4]));bad|=bool(why);continue
    try:ok=json.load(open(f"{O}/M.{s}"))==mod
    except (OSError,ValueError):ok=False
    if not ok:why.append("X: the elimination was run with another near/far model")
    x=re.search(r"^ELIM A "+s+r": places left (\d+); 5 \+ paid (\d+) \+ groups (\d+) \+ classes (\d+) \+ near and far points (\d+) = (\d+)$",X,re.M);total=None
    if not x:why.append("X: elimination not finished")
    else:
        left,pay,gr,cl,J,total=map(int,x.groups())
        if left and a==[0,1,2,3,4]:   # last step: lattice.py, forbidden.cpp, solve.cpp
            z=re.search(r"^LATTICE \|S\| <= 5 \+ 17 \+ (\d+) = (\d+)$","\n".join(rd(f"{O}/Z.{s}")),re.M);total=int(z.group(2)) if z else None
            if not z:why.append("Z: last step not finished")
            else:pay,gr,cl,J=17,0,0,int(z.group(1))
    if total and total>129:why.append(f"count {total} > 129")
    print(f"{{{nm}}}: plane {len(U)-len(mis)}/{len(U)} squares; charts {clo}/{tot} sectors; ends {len(E)}, {n3} by Lemma 3; "+(f"5 + paid {pay} + groups {gr} + classes {cl} + near, far"+(", lattice" if x and left else "")+f" {J} = {total}" if total else "no count")+f" => {'OPEN: '+'; '.join(why[:4]) if why else 'CLOSED |S|<=%d'%total}")
    bad|=bool(why)
sys.exit(1 if bad else 0)
