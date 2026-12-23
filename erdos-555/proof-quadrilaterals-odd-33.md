# R_k(C₄) ≤ k² + k − 2 for every odd k ≥ 33

Upper bounds by others known to us: k² + k + 1 for every k ≥ 2 (Chung 1974, Irving 1974), and k² + k − 1 for even k ≥ 6
(T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286-294).
For k ≥ 81 the bound below also follows from Theorem 5 of J. Davies, [Completing rectangle-free arrays to projective planes](https://hexagonmath.org/pdf/2612.04037)
(preprint, 18 December 2026), together with Baer's theorem. That work is earlier; the part not covered by it is odd k from 33 to 79.

The proof is by hand, except that a finite list of integer inequalities for 33 ≤ k ≤ 81 is checked by a short program.
It has not been peer reviewed, and no human expert has read it yet.

$`R_k(C_4)`$ is the least $`n`$ such that every colouring of the edges of $`K_n`$ with $`k`$ colours contains a monochromatic four-cycle.

**Theorem 1.** For every odd $`k\ge 33`$, $`\;R_k(C_4)\le k^2+k-2`$.

**Theorem 2.** Let $`k\ge 33`$ be odd and $`n=k^2+k-2`$. Every $`C_4`$-free graph on $`n`$ vertices satisfies $`\sum_v (k+1-d(v))\ge 3k+3`$.

*Theorem 2 implies Theorem 1.* Suppose the edges of $`K_n`$, $`n=k^2+k-2`$, are coloured with $`k`$ colours and no colour contains a $`C_4`$. Let $`d_c(v)`$ be the degree of $`v`$ in colour $`c`$. For each $`v`$, $`\sum_c (k+1-d_c(v))=k(k+1)-(n-1)=3`$. So the $`k`$ numbers $`\Sigma_c=\sum_v (k+1-d_c(v))`$ add to $`3n=k(3k+3)-6`$, and some $`\Sigma_c`$ is at most $`3k+2`$. This contradicts Theorem 2. $`\square`$

The proof of Theorem 2 is by contradiction. A graph violating it is shown to be so close to the polarity graph of a projective plane of order $`k`$ that such a plane, with a polarity, can be rebuilt; the polarity has fewer than $`k+1`$ absolute points, contrary to a theorem of Baer. For $`k\ge 83`$ all estimates are done by hand; for the twenty-five odd values $`33\le k\le 81`$ a finite list of explicit integer inequalities, stated in Section 4, is checked by the short program [code/quadrilaterals_odd_33.py](code/quadrilaterals_odd_33.py).

## 1. Notation and identities

Let $`k\ge33`$ be odd, $`n=k^2+k-2`$, and let $`G`$ be a $`C_4`$-free graph on the vertex set $`V`$, $`|V|=n`$. Two distinct vertices have at most one common neighbour; we call this *the codegree condition*. $`N(v)`$ is the neighbourhood of $`v`$, and $`\binom a2=a(a-1)/2`$.

* $`\delta(v)=k+1-d(v)`$. $`L,F,H`$ are the sets of vertices with $`\delta>0`$, $`\delta=0`$, $`\delta<0`$ (*low*, *full*, *high*). $`l=|L|`$, $`P=\sum_L\delta`$, $`Q=\sum_H|\delta|`$, $`X=\sum_L\delta^2`$, and $`j(h)=|\delta(h)|`$ for $`h\in H`$.
* $`S(v)=\sum_{u\in N(v)}\delta(u)`$, $`\;T(v)=|N(v)\cap L|`$.
* $`M(v)=\{w\ne v: v,w \text{ have no common neighbour}\}`$, $`m(v)=|M(v)|`$. The relation $`w\in M(v)`$ is symmetric.
* $`V_0=\{v: \delta(v)=0,\ m(v)=0\}`$, $`\;g_0(x)=|N(x)\cap V_0|`$.
* $`E=P-l=\sum_L(\delta-1)`$, $`\;Y=\sum_L(\delta-1)(\delta-2)`$; hence $`X=P+2E+Y`$.
* $`B=\sum_{F\cup H}m`$, $`\;B''=\sum_{v\in F\cup H}|M(v)\cap L|\le B`$.
* $`S_{LL}=\sum_{u\in L}\sum_{w\in N(u)\cap L}\delta(w)`$, $`\;\sigma=S_{LL}-\sum_LT\ge0`$.
* For $`h\in H`$, $`f(h)`$ is the number of non-low neighbours of $`h`$, so $`T(h)=k+1+j-f`$.

We assume that Theorem 2 fails for $`G`$. The number $`P-Q=\sum_v\delta(v)=n(k+1)-2e(G)`$ is even, as is $`3k+3`$; so

```math
P-Q=3k+3-b,\qquad b\ \text{even},\ b\ge2 .
```

**(T1)** $`m(v)=k\,\delta(v)+S(v)-3`$.
By the codegree condition, $`n-1-m(v)=\sum_{u\in N(v)}(d(u)-1)=k\,d(v)-S(v)`$.

**(T2)** For $`u\neq v`$, $`|N(v)\cap M(u)|-|N(u)\cap M(v)|`$ equals $`\delta(u)-\delta(v)`$ if $`u,v`$ are not adjacent, and $`0`$ if they are.
Let $`A`$ be the adjacency matrix, $`J`$ the all-ones matrix, $`\Delta`$ the diagonal matrix of degrees, and $`\mathcal M`$ the matrix of the relation $`w\in M(v)`$. Then $`A^2=J-I-\mathcal M+\Delta`$. Since $`A`$ commutes with $`A^2`$, $`A\mathcal M-\mathcal MA=(AJ-JA)+(A\Delta-\Delta A)`$; the $`(v,u)`$ entry is $`d(v)-d(u)+A_{vu}(d(u)-d(v))`$.

**(T3)** $`B+S_{LL}+X+\sum_Hjf=3k+9-(k+1)b+Q+3l`$.
By (T1) and $`\sum_VS=\sum_Vd\,\delta`$, $`\sum_Vm=(2k+1)(P-Q)-\sum_V\delta^2-3n`$. Also $`\sum_LS=S_{LL}-\sum_HjT`$, so $`\sum_Lm=kP+S_{LL}-\sum_HjT-3l`$. Subtract, and use $`jT=j(k+1)+j^2-jf`$ and $`3(k+1)^2-3n=3k+9`$.

Inserting $`l=P-E`$, $`X=P+2E+Y`$ and $`P=3k+3-b+Q`$ gives

```math
5E+B+S_{LL}+Y+\sum_Hjf=9k+15-(k+3)b+3Q,\qquad\text{so}\qquad 5E\le 9k+15-(k+3)b+3Q. \qquad\qquad \text{(E)}
```

**(X)** $`X\le 9k+15-(k+3)b+3Q=3P+6-kb\le 7k+9+3Q`$.
*Proof.* At least $`l-E`$ low vertices $`v`$ have $`\delta(v)=1`$, so $`d(v)=k`$ is odd. By the codegree condition $`N(v)`$ induces a graph of maximum degree at most 1, so some $`w\in N(v)`$ has no common neighbour with $`v`$. If $`w`$ is low, $`v`$ contributes at least 1 to $`S_{LL}`$. Otherwise $`v\in M(w)`$, and the pair $`(w,v)`$ contributes 1 to $`B`$. Hence $`B+S_{LL}\ge l-E`$. By (T3), $`X\le 3k+9-(k+1)b+Q+2l+E\le 3k+9-(k+1)b+Q+2P`$. $`\square`$

**(MH)** Put $`u=E+b-Q`$, so $`l=3k+3-u`$. Then

```math
\sum_F(T-2)(T-3)+\sum_L(T-1)(T-2)+2\sigma+(B-B'')+Y+\sum_H\big[(k+1+j)(k-4)+6-(2k-3)f+f^2\big]
```

```math
=\rho(u):=u^2-(2k+5)u-(k-2)Q+12k+6-2b .
```

*Proof.* Count ordered pairs of distinct low vertices, with and without a common neighbour:
$`l^2-l=\sum_V(T^2-T)+\sum_{u\in L}|M(u)\cap L|`$, where $`\sum_{u\in L}|M(u)\cap L|=\sum_Lm-B''=kP+S_{LL}-\sum_HjT-3l-B''`$.
On $`F`$ write $`T^2-T=(T-2)(T-3)+4T-6`$, and on $`L`$ write $`T^2-T=(T-1)(T-2)+2T-2`$. Use $`\sum_FT=(k+1)l-P-\sum_LT-\sum_HT`$ and $`|F|=n-l-|H|`$. This gives

```math
\sum_F(T-2)(T-3)+\sum_L(T-1)(T-2)=l^2-(4k+6)l+(4-k)P+6n+B''-\sigma+\sum_LT+\sum_H[jT-T^2+5T-6].
```

By (T3), $`\sum_LT=3k+9-(k+1)b+Q+3l-B-\sigma-P-2E-Y-\sum_Hjf`$. As $`T=k+1+j-f`$ on $`H`$, $`jT-T^2+5T-6-jf=-[(k+1+j)(k-4)+6-(2k-3)f+f^2]`$. What remains on the right is
$`l^2-(4k+3)l+(3-k)P+6n+3k+9-(k+1)b+Q-2E`$. Substituting $`P=l+E`$, $`l=3k+3-u`$, $`E=u-b+Q`$ gives $`\rho(u)`$. $`\square`$

## 2. There are no high vertices

**Step 1: $`Q\le18`$.** Let $`H\ne\emptyset`$, and let $`s(h)`$ be the sum of $`\delta`$ over the low neighbours of $`h\in H`$. As $`m(h)\ge0`$, (T1) gives $`s(h)\ge kj(h)+3`$. Low vertices have degree at most $`k`$, so by the codegree condition $`\sum_Hs^2\le kX+(P^2-X)`$. Also $`k^2j^2\le(s-3)^2=s^2-6s+9\le s^2-6kj-9`$. With $`P\le3k+1+Q`$ and (X),

```math
k^2\sum_Hj^2\le(k-1)(7k+9+3Q)+(3k+1+Q)^2-6kQ-9=\psi(Q)-9,\quad \psi(Q)=Q^2+(3k-1)Q+16k^2+8k-8 .
```

Since $`Q\le\sum_Hj^2`$, $`\;\gamma(Q):=Q^2-(k^2-3k+1)Q+16k^2+8k-17\ge0`$. Now $`\gamma`$ is convex, $`\gamma(x)=\gamma(k^2-3k+1-x)`$, and $`\gamma(19)=-3k^2+65k+325<-9`$ for $`k\ge33`$. So $`Q\le18`$ or $`Q>q_0:=k^2-3k-18`$.

Suppose $`Q>q_0`$. By Cauchy's inequality $`|H|\ge Q^2/\sum_Hj^2\ge k^2Q^2/\psi(Q)`$, which is increasing in $`Q>0`$. Moreover $`\psi(q_0)=\gamma(q_0)+k^2q_0+9<k^2q_0`$, because $`\gamma(q_0)=\gamma(19)<-9`$. So $`|H|>q_0`$ and $`l\le n-|H|<4k+16`$. From $`X\ge0`$ and (X), $`b\le(9k+15+3Q)/(k+3)`$, hence $`P=3k+3-b+Q\ge kQ/(k+3)>0`$. By Cauchy and (X), $`P^2\le lX\le l(3P+6-kb)<3lP`$, so $`P<3l<12k+48`$. But $`P\ge kq_0/(k+3)\ge\frac{11}{12}(k^2-3k-18)`$, and $`\frac{11}{12}(k^2-3k-18)-12k-48`$ is increasing for $`k\ge33`$ and positive at $`k=33`$ (its value is $`891-444`$). This is a contradiction.

**Step 2: $`H=\emptyset`$.** Let $`H\neq\emptyset`$, so $`1\le Q\le18`$. For $`h\in H`$ let $`e(h)`$ be the sum of $`\delta-1`$ over its low neighbours, so $`e(h)\le E`$. Then (T1) gives

```math
0\le m(h)\le e(h)-f(h)-(k-1)(j-1)-1,\quad\text{so}\quad f(h)\le E-1-(k-1)(j-1);\ \text{in particular }E\ge1 .
```

In (MH) every term on the left is non-negative; the bracket is at least $`(k+2)(k-4)+6-(2k-3)^2/4=k-\frac{17}4`$. So $`\rho(u)\ge0`$. By (E), $`u\le(9k+15-(k-2)b-2Q)/5\le(7k+19)/5<2k-2`$. As $`\rho`$ is convex and $`\rho(7)=\rho(2k-2)=20-2k-(k-2)Q-2b<0`$, we get $`u\le6`$. Hence $`E\le Q+6-b\le Q+4\le22`$. So every $`j(h)=1`$, $`|H|=Q`$ and $`f(h)\le E-1\le k-2`$.

For $`j=1`$ and $`0\le f\le k-2`$ the bracket decreases in $`f`$, so it is at least its value $`(k-E)^2+E-4`$ at $`f=E-1`$. This decreases in $`E<k`$, so it is at least $`(k-Q-4)^2+Q`$. On the other side $`E\ge1`$ and $`b\ge2`$ give $`u\ge3-Q`$, and $`\rho`$ is decreasing for $`u\le6`$. So $`\rho(u)\le(Q-3)^2+(2k+5)(Q-3)-(k-2)Q+12k+2`$, and (MH) yields

```math
Q\big[(k-Q-4)^2+Q\big]\le(k+7)Q+(Q-3)^2+6k-13 .
```

If $`Q=1`$ this is $`(k-5)^2+1\le7k-2`$, false for $`k\ge33`$. If $`2\le Q\le18`$, then $`(Q-3)^2=Q^2-6Q+9\le12Q+9`$, so the right side is at most $`(k+19)Q+6k-4`$. For $`Q=2`$ this is less than $`2(4k+19)`$, while the left side is $`2[(k-6)^2+2]`$, which is larger. For $`3\le Q\le18`$ the right side is at most $`(3k+19)Q`$, and the left side is at least $`Q[(k-22)^2+18]`$, since $`(k-Q-4)^2+Q`$ decreases in $`Q\le18`$. But $`(k-22)^2+18>3k+19`$ for $`k\ge33`$ (at $`k=33`$ this is $`139>118`$). This is a contradiction.

**From now on $`H=\emptyset`$, $`Q=0`$, $`P=3k+3-b`$.** By (T1), $`S(v)=3+m(v)`$ for $`v\in F`$, and $`S(v)=3`$ for $`v\in V_0`$. For $`v\in V_0`$ and $`u\ne v`$, (T2) gives

```math
|N(v)\cap M(u)|=\begin{cases}\delta(u)&u,v\text{ not adjacent},\\0&u,v\text{ adjacent.}\end{cases} \qquad\qquad \text{(2)}
```

## 3. Two budgets and nine cases

Put $`s=E+b`$, so $`l=3k+3-s`$, and $`t(v)=T(v)-3`$ for $`v\in F`$. Note $`\sigma=\sum_L(S-T)`$. With $`Q=0`$, (MH) reads

```math
\sum_F(t^2+t)+\sum_L(T-1)(T-2)+(B-B'')+2\sigma+Y=R:=s^2-(2k+5)s-2b+12k+6. \qquad\qquad \text{(M)}
```

Moreover

```math
2B+\sum_F(t^2-t)+\sum_L(T-1)(T-2)+(B-B'')+4\sigma+3Y=C_1:=12k+6+s^2-7E-(2k+7)b. \qquad\qquad \text{(C)}
```

*Proof of (C).* On $`F`$, $`t=m-(S-T)`$, and
$`\sum_F(S-T)=\sum_{u\in L}(\delta(u)-1)(k+1-\delta(u)-T(u))=(k+1)E-(2E+Y)-\sigma`$,
since $`\sum_{u\in L}(\delta(u)-1)T(u)=\sum_L(S-T)=\sigma`$. So $`2\sum_Ft=2B-2(k-1)E+2Y+2\sigma`$. Subtract this from (M). $`\square`$

**The nine cases.** The left side of (M) is non-negative, so $`R\ge0`$. By (E), $`s\le(7k+19)/5<2k-2`$. $`R`$ is convex in $`s`$ and equals $`20-2k-2b<0`$ at $`s=7`$ and at $`s=2k-2`$. So $`s\le6`$, and

```math
(b,E)\in\{(2,0),(2,1),(2,2),(2,3),(2,4),(4,0),(4,1),(4,2),(6,0)\}.
```

All of $`t^2\pm t`$, $`(T-1)(T-2)`$, $`S-T`$ (on $`L`$), $`B-B''`$, $`Y`$ are non-negative integers, so

```math
2B+\sum_L[(T-1)(T-2)+4(S-T)]\le C_1, \qquad\qquad \text{(C′)}
```

```math
\sum_F(t^2+t)+\sum_L[(T-1)(T-2)+2(S-T)]\le R. \qquad\qquad \text{(M′)}
```

A vertex outside $`V_0`$ is low, or full with $`m\ge1`$; so $`|V\setminus V_0|\le l+B`$, and

```math
|V_0|\ge n-l-\tfrac12C_1+\tfrac12\sum_L[(T-1)(T-2)+4(S-T)],\qquad |V_0|\ge W:=k^2-2k-5+s-\lfloor C_1/2\rfloor. \qquad\qquad \text{(3)}
```

$`C_1`$ equals $`8k-4+E^2-3E`$, $`4k-6+E^2+E`$, $`0`$ for $`b=2,4,6`$. So in all cases $`C_1\le8k`$, $`n-l-\frac12C_1\ge k^2-6k-1`$, and $`W\ge k^2-6k-1`$. At most $`E\le4`$ vertices have $`\delta\ge2`$, and $`0\le S(v)-T(v)\le E`$ for all $`v`$.

## 4. Transversals, vertices with few neighbours in $`V_0`$, and the parameters

**(4)** *If $`u\in F`$ and $`x\in M(u)`$, then $`g_0(x)=0`$. If $`u`$ is low and $`g_0(u)>0`$, then $`M(u)\subseteq L`$.*
Let $`v\in N(x)\cap V_0`$. Then $`v\ne u`$, as $`M(v)=\emptyset\neq M(u)`$. If $`v`$ is adjacent to $`u`$, it is a common neighbour of $`x`$ and $`u`$; if not, (2) gives $`N(v)\cap M(u)=\emptyset`$, although it contains $`x`$. Both are impossible. The second statement follows from the first by the symmetry of $`M`$.

A vertex $`u`$ is *active* if $`\delta(u)=1`$ and $`g_0(u)>0`$. For active $`u`$ put $`D_u=M(u)\cup\{u\}`$ and $`q(u)=S(u)-2\ge-2`$. By (4), (T1) and (2):

**(5)** $`D_u\subseteq L`$, $`|D_u|=k+q(u)`$, and *every $`v\in V_0`$ has exactly one neighbour in $`D_u`$.* For active $`u,w`$: $`u\in D_w\iff w\in D_u`$.

**(6)** *If $`u,w`$ are active and $`x\in D_w\setminus D_u`$, then $`g_0(x)\le|D_u\setminus D_w|`$.*
Each $`v\in N(x)\cap V_0`$ has one neighbour $`y`$ in $`D_u`$. It is not in $`D_w`$, as $`x`$ is the only neighbour of $`v`$ in $`D_w`$. Different $`v`$ give different $`y`$, by the codegree condition for $`x,y`$.

For an integer $`\theta\ge0`$ let $`Z(\theta)=\{x\in V:g_0(x)\le\theta\}`$. Put

```math
J_1(z,\theta)=2z(k-3-\theta)-2E-z(z-1),\qquad J_2(y,\theta)=2y(k-\theta-E-4)-y(y-1),
```

```math
J_1^L(z,\theta)=J_1(z,\theta)+2z,\qquad J_2^L(y,\theta)=J_2(y,\theta)+4y .
```

Let $`F_1=\{w\in F:m(w)\ge1\}`$ and $`f_x=|N(x)\cap F_1|`$. As $`H=\emptyset`$, $`T(x)+f_x+g_0(x)=d(x)`$.

**Lemma 1.** *If $`Z'\subseteq Z(\theta)`$ and $`|Z'|=z`$, then $`2B+\sum_{L\cap Z'}(T-1)(T-2)\ge J_1(z,\theta)`$. Hence $`J_1(z,\theta)\le C_1`$ whenever $`|Z(\theta)|\ge z`$.*
*Proof.* Let $`\varphi`$ vertices of $`Z'`$ be full. For $`w\in F_1`$ let $`d'(w)=|N(w)\cap Z'|`$, and let $`U=\{w\in F_1\setminus Z':d'(w)\ge1\}`$. As $`d'\le[d'\ge1]+\binom{d'}2`$ and $`\sum_w\binom{d'(w)}2\le\binom z2`$, we have $`\sum_{Z'}f_x=\sum_{F_1}d'\le|U|+\varphi+\binom z2`$. Now $`m\ge1`$ on $`U`$; $`m(x)=S(x)-3\ge T(x)-3`$ for full $`x\in Z'`$; and $`\frac12(T-1)(T-2)\ge T-2`$ for low $`x\in Z'`$. So

```math
B+\tfrac12\sum_{L\cap Z'}(T-1)(T-2)\ge\sum_{Z'}(f_x+T(x))-\varphi-\tbinom z2-3\varphi-2(z-\varphi)=\sum_{Z'}(d-g_0)-2\varphi-2z-\tbinom z2 .
```

Finally $`\sum_{Z'}d\ge z(k+1)-(z-\varphi)-E=zk+\varphi-E`$, $`\sum_{Z'}g_0\le z\theta`$ and $`\varphi\le z`$. The last claim follows from (C′). $`\square`$

**Lemma 2.** *If $`Z(\theta)`$ contains $`y`$ vertices with $`\delta\le1`$, then $`J_2(y,\theta)\le R`$.*
*Proof.* Let $`Z'`$ be a set of $`y`$ such vertices, $`Y_2=\{\delta\ge2\}`$ (so $`|Y_2|\le E`$), and $`F_+=\{w\in F:t(w)\ge1\}`$. For full $`w`$, $`m(w)=t(w)+(S(w)-T(w))`$, and $`S(w)>T(w)`$ only if $`w`$ has a neighbour in $`Y_2`$. So each $`w\in F_1`$ is in $`F_+`$ or has a neighbour in $`Y_2`$. A vertex $`x\in Z'`$ is not in $`Y_2`$, so it has at most one common neighbour with each vertex of $`Y_2`$, and $`f_x\le E+|N(x)\cap F_+|`$. Since $`T(x)+f_x=d(x)-g_0(x)\ge k-\theta`$, summing over $`Z'`$ as in Lemma 1 gives $`y(k-\theta-E)\le\sum_{Z'}T+|F_+|+\binom y2`$.
We bound $`\sum_{Z'}T+|F_+|`$ by terms of (M′). A full $`x\in Z'`$ contributes $`T(x)+[x\in F_+]=t+3+[t\ge1]\le4+\frac12(t^2+t)`$. A low $`x\in Z'`$ contributes $`T\le2+\frac12(T-1)(T-2)`$. A vertex of $`F_+\setminus Z'`$ contributes $`1\le\frac12(t^2+t)`$. Different vertices use different terms, so $`\sum_{Z'}T+|F_+|\le4y+\frac12R`$. $`\square`$

For sets of low vertices both bounds improve.

**Lemma 1L.** *If $`Z(\theta)\cap L`$ contains $`z`$ vertices, then $`J_1^L(z,\theta)\le C_1`$.*
*Proof.* In the proof of Lemma 1 take $`Z'\subseteq Z(\theta)\cap L`$, so $`\varphi=0`$. The displayed inequality becomes $`B+\frac12\sum_{Z'}(T-1)(T-2)\ge\sum_{Z'}(d-g_0)-2z-\binom z2`$, and $`\sum_{Z'}d\ge zk-E`$. So $`2B+\sum_{Z'}(T-1)(T-2)\ge2z(k-2-\theta)-2E-z(z-1)=J_1^L(z,\theta)`$. Use (C′). $`\square`$

**Lemma 2L.** *If $`Z(\theta)`$ contains $`y`$ vertices with $`\delta=1`$, then $`J_2^L(y,\theta)\le R`$.*
*Proof.* In the proof of Lemma 2 take $`Z'`$ to consist of these vertices. Then no $`x\in Z'`$ is full, each contributes $`T(x)\le2+\frac12(T-1)(T-2)`$, and $`F_+\cap Z'=\emptyset`$. So $`\sum_{Z'}T+|F_+|\le2y+\frac12R`$, and $`y(k-\theta-E)\le2y+\frac12R+\binom y2`$. $`\square`$

**Corollary 3.** *$`|Z(\theta)|\le z`$ holds if*

```math
J_1(z+1,\theta)>C_1,\quad\text{or}\quad z\ge E\ \text{and}\ J_2(z-E+1,\theta)>R. \qquad\qquad \text{(J)}
```

(Otherwise take $`z+1`$ vertices of $`Z(\theta)`$, respectively $`z-E+1`$ vertices of $`Z(\theta)`$ with $`\delta\le1`$.)
In the same way, $`|Z(\theta)\cap L|\le z`$ holds if

```math
J_1^L(z+1,\theta)>C_1,\quad\text{or}\quad z\ge E\ \text{and}\ J_2^L(z-E+1,\theta)>R. \qquad\qquad \text{(JL)}
```

**Parameters.** For the given $`k`$ and the case $`(b,E)`$ of $`G`$ fix integers $`z_0,\theta,\kappa,z_1,\theta_2`$ as follows. For $`k\ge43`$, in all nine cases,

```math
z_0=z_1=6,\quad\theta=\theta_2=\lfloor(k+5)/4\rfloor,\quad\kappa=12 .
```

For $`k\in\{35,37,39,41\}`$ take them from the first table, for $`k=33`$ from the second.

| $`(b,E)`$ | $`z_0`$ | $`\theta`$ | $`\kappa`$ | $`z_1`$ | $`\theta_2`$ |
|---|---|---|---|---|---|
| (2,0), (4,0), (4,1), (4,2), (6,0) | 5 | 6 | 12 | 6 | 9 |
| (2,1), (2,2) | 5 | 7 | 11 | 7 | 11 |
| (2,3) | 5 | 13 | 9 | 6 | 14 |
| (2,4) | 5 | 22 | 7 | 5 | 23 |

| $`k=33`$, $`(b,E)`$ | (2,0) | (2,1) | (2,2) | (2,3) | (2,4) | (4,0) | (4,1) | (4,2) | (6,0) |
|---|---|---|---|---|---|---|---|---|---|
| $`z_0`$ | 5 | 5 | 5 | 5 | 4 | 2 | 2 | 2 | 0 |
| $`\theta`$ | 5 | 6 | 8 | 13 | 8 | 4 | 3 | 4 | 0 |
| $`\kappa`$ | 9 | 9 | 9 | 7 | 7 | 7 | 9 | 7 | 7 |
| $`z_1`$ | 5 | 6 | 8 | 9 | 5 | 4 | 3 | 3 | 0 |
| $`\theta_2`$ | 6 | 11 | 16 | 20 | 24 | 16 | 18 | 27 | 30 |

Always $`z_0\le z_1\le\theta\le\theta_2`$ and $`\kappa\ge7`$. Let
$`K=\min_{0\le i\le E}\big[(\kappa-i-1)(\kappa-i-2)+4i\big]`$ and $`K'=\min_{0\le i\le E}\big[(\kappa-i-1)(\kappa-i-2)+2i\big]`$; as $`E\le4`$, both are positive. We use the following numerical conditions.

* **(a)** (J) holds for $`(z,\theta)=(z_0,\theta)`$. **(b)** (JL) holds for $`(z,\theta)=(z_1,\theta_2)`$. **(c)** $`W>z_0`$.
* **(d)** $`E+z+\big\lfloor(C_1-\max(0,J_1(z,\theta)))/K\big\rfloor\le\theta`$ for every $`0\le z\le z_0`$ with $`J_1(z,\theta)\le C_1`$; or $`E+z_0+\lfloor R/K'\rfloor\le\theta`$.
* **(e)** Let $`q,g,a_1,a_2,a_3,r`$ be integers with $`-2\le q\le\kappa-3`$, $`0\le g\le\theta`$, $`a_1\ge a_2\ge a_3\ge0`$, $`a_1+a_2+a_3+g=k+q`$, $`r\le k-a_1`$, $`r\ge-2`$, $`q+r\ge0`$. If

```math
W\le(k-1)\min(g,E)+a_1(k+2-a_2)+(a_2+a_3)(k+2-a_1), \qquad\qquad \text{(7)}
```

```math
W\le k(k-r)+(q+r)(2+r), \qquad\qquad \text{(8)}
```

```math
J_1^L(q+r,\,r+2)\le C_1,\qquad\text{and}\quad J_2^L(q+r-E,\,r+2)\le R\ \text{ if }q+r>E, \qquad\qquad \text{(8′)}
```

then $`\min(r+2,\,q+r)\le\theta_2`$.
* **(f)** For $`3\le c\le3+z_0`$: $`2c<k+1`$, $`c(k+1)<k^2+k+1`$, $`(k-1)\binom c2+(k+1)<k^2+k+1-c`$.

**Lemma 4.** *Conditions (a)–(f) hold for every odd $`k\ge33`$ in each of the nine cases.*
*Proof.* For $`33\le k\le81`$ there are finitely many integer inequalities; they are verified by [code/quadrilaterals_odd_33.py](code/quadrilaterals_odd_33.py).

Let $`k\ge83`$. Then $`\frac{k+3}4\le\theta\le\frac{k+5}4`$, as $`k`$ is odd.
(a), (b): $`J_1(7,\theta)=14(k-3-\theta)-2E-42\ge\frac{21}2k-\frac{203}2-2E\ge\frac{21}2k-\frac{219}2>8k\ge C_1`$, and $`J_1^L\ge J_1`$.
(c): $`W\ge k^2-6k-1>6`$.
(d), first alternative: the values of $`(11-i)(10-i)+4i`$ for $`i=0,\dots,4`$ are $`110,94,80,68,58`$, so $`K\ge58`$. The left side is at most $`4+6+\frac{8k}{58}`$, and $`10+\frac{4k}{29}\le\frac{k+3}4`$ is equivalent to $`13k\ge1073`$, true for $`k\ge83`$.
(e): Suppose (8) holds and $`\min(r+2,q+r)\ge\theta_2+1`$; in particular $`r+2\ge\theta_2+1`$. Then $`r\ge\theta-1\ge r_0:=\frac{k-1}4`$. As $`a_1\ge\frac13(k+q-g)\ge\frac13(k-2-\frac{k+5}4)`$, we have $`r\le k-a_1\le r_1:=\frac{9k+13}{12}`$. From (8), $`W\ge k^2-6k-1`$ and $`q\le9`$ we get $`k(r-6)\le1+(9+r)(2+r)`$, that is $`\varphi(r):=r^2+(11-k)r+6k+19\ge0`$. But $`\varphi`$ is convex, $`16\varphi(r_0)=-3k^2+142k+261<0`$ and $`144\varphi(r_1)=-27k^2+2130k+4621<0`$ for $`k\ge83`$, a contradiction. ((7) and (8′) are not needed here.)
(f): $`c\le9`$; $`18<k+1`$, $`9(k+1)<k^2+k+1`$, and $`(k-1)\binom c2+(k+1)+c\le36(k-1)+k+10<k^2+k+1`$. $`\square`$

Put $`Z=Z(\theta)`$ and

```math
Z_1=\{x\in L:\ \delta(x)\ge2,\ \text{or }x\in Z,\ \text{or }S(x)\ge\kappa\},\qquad L_1=L\setminus Z_1 .
```

**Lemma 5.** *$`|Z|\le z_0`$, $`|Z(\theta_2)\cap L|\le z_1`$, $`|V_0|>|Z|`$, and $`|Z_1|\le\theta`$.*
*Proof.* The first three statements are (a), (b), (c) with Corollary 3 and (3). Let $`x`$ be low with $`S(x)\ge\kappa`$. Then $`i=S-T\in[0,E]`$ and $`T\ge\kappa-i\ge3`$. As $`(T-1)(T-2)`$ is non-decreasing on $`T=1,2,3,\dots`$, $`(T-1)(T-2)+4i\ge K`$. Let $`z=|Z|`$ and let $`N`$ be the number of such $`x`$ outside $`Z`$. By Lemma 1 for $`Z'=Z`$ and (C′), $`J_1(z,\theta)\leq C_1`$ and $`\max(0,J_1(z,\theta))+NK\le C_1`$. Likewise $`(T-1)(T-2)+2i\ge K'`$, and (M′) gives $`NK'\le R`$. So $`|Z_1|\le E+z+N`$ is at most $`\theta`$ by (d). $`\square`$

## 5. Three classes

**Reference triple.** Let $`N_5`$ be the number of vertices with $`\delta=1`$ and $`S\ge5`$. Each satisfies $`(T-1)(T-2)+4(S-T)\ge10`$: here $`S-T\le E\le4`$, for $`S=5`$ the values at $`T=1,\dots,5`$ are $`16,12,10,10,12`$, and for larger $`S`$ with the same $`S-T`$ the value is not smaller. So $`10N_5\le C_1\le8k`$ by (C′), and by (3) $`|V_0|\ge k^2-6k-1+5N_5`$. At most $`kN_5`$ vertices of $`V_0`$ have a neighbour of this kind, and at most $`4(k-1)`$ have a neighbour with $`\delta\ge2`$. Since $`(k-5)N_5\le\frac45k(k-5)<k^2-10k+3`$ (the difference is $`\frac15k^2-6k+3>0`$ for $`k\ge30`$), some $`v_0\in V_0`$ has no neighbour of either kind. As $`S(v_0)=3`$, its low neighbours are three vertices $`u_1,u_2,u_3`$ with $`\delta=1`$ and $`S\le4`$. They are active, and $`p_i:=q(u_i)\le2`$. By (5), applied to $`v_0`$ and $`D_y`$:

*every active $`y`$ lies in exactly one of $`D_{u_1},D_{u_2},D_{u_3}`$.*

**Lemma 6.** *Let $`w\in L_1`$. Then $`D_w\cap L_1=D_{u_i}\cap L_1`$ for some $`i`$.*
*Proof.* $`w`$ is active and $`q:=q(w)=S(w)-2\in[-2,\kappa-3]`$. Let $`a_i`$ be the number of active vertices in $`D_w\cap D_{u_i}`$, and $`g`$ the number of non-active vertices of $`D_w`$. The latter are low with $`\delta\ge2`$ or $`g_0=0`$, so they lie in $`Z_1`$ and $`g\le\theta`$. By the italicised statement, $`a_1+a_2+a_3+g=|D_w|=k+q`$. Number the $`u_i`$ so that $`a_1\ge a_2\ge a_3`$.

By (5), $`|V_0|=\sum_{x\in D_w}g_0(x)`$. An active $`x\in D_w\cap D_{u_i}`$ is not in $`D_{u_j}`$ for $`j\ne i`$, so by (6) $`g_0(x)\le|D_{u_j}\setminus D_w|\le k+2-a_j`$. Use $`j=2`$ for $`i=1`$ and $`j=1`$ for $`i=2,3`$. A non-active vertex has $`g_0=0`$, or it is one of the at most $`E`$ vertices with $`\delta\ge2`$, and then $`g_0\le k-1`$. This gives (7).

Let $`|D_w\cap D_{u_1}|=k-r`$, so $`r\le k-a_1`$. The set $`\mathcal P=D_w\setminus D_{u_1}`$ has $`q+r\ge0`$ vertices, and $`\mathcal Q=D_{u_1}\setminus D_w`$ has $`p_1+r\le2+r`$ vertices; so $`r\ge-2`$. By (6), $`g_0\le2+r`$ on $`\mathcal P`$, and $`g_0\le k`$ on the rest of $`D_w`$. This gives (8). By (5), $`\mathcal P\subseteq D_w\subseteq L`$ and $`\mathcal Q\subseteq D_{u_1}\subseteq L`$. So $`\mathcal P`$ consists of $`q+r`$ vertices of $`Z(r+2)\cap L`$, at most $`E`$ of them with $`\delta\ge2`$, and Lemmas 1L and 2L give (8′).

By (6), $`g_0\le|\mathcal Q|`$ on $`\mathcal P`$, and, with $`w`$ and $`u_1`$ exchanged, $`g_0\le|\mathcal P|`$ on $`\mathcal Q`$. By (e), $`|\mathcal Q|\le r+2\le\theta_2`$ or $`|\mathcal P|=q+r\le\theta_2`$. Let $`\{\mathcal A,\mathcal B\}=\{\mathcal P,\mathcal Q\}`$ with $`|\mathcal A|\le\theta_2`$. Then $`\mathcal B\subseteq Z(\theta_2)\cap L`$, so $`|\mathcal B|\le z_1\le\theta`$. So $`\mathcal A\subseteq Z`$ and $`|\mathcal A|\le z_0\le\theta`$. So $`\mathcal B\subseteq Z`$. As $`L_1\cap Z=\emptyset`$, $`D_w\cap L_1=D_{u_1}\cap L_1`$. $`\square`$

Put $`X_i=D_{u_i}\cap L_1`$. All vertices of $`L_1`$ are active, so $`X_1,X_2,X_3`$ partition $`L_1`$ (some may be empty), and for $`w\in L_1`$ the set $`D_w\cap L_1`$ is the class $`X_i`$ containing $`w`$. Hence

**(9)** *two different vertices of $`L_1`$ have no common neighbour if and only if they lie in the same $`X_i`$.*

## 6. Putting vertices back

Let $`V^*=V\setminus Z`$ and $`L^*=L\setminus Z`$. Then $`L_1\subseteq L^*`$ and $`L^*\setminus L_1\subseteq Z_1`$. Let $`x\in L^*`$. Since $`g_0(x)>\theta\ge|Z_1|`$, the codegree condition gives $`v_x\in N(x)\cap V_0`$ that is adjacent to no vertex of $`Z_1`$ other than $`x`$. Fix one such $`v_x`$ for each $`x`$. As $`S(v_x)=3`$, the low neighbours of $`v_x`$ form a set $`\{x\}\cup R_x`$ with $`x\notin R_x\subseteq L_1`$ and $`|R_x|=3-\delta(x)`$. By (9), $`R_x`$ has at most one vertex in each class. Let $`A(x)`$ be the set of $`i`$ for which $`R_x\cap X_i=\emptyset`$. So $`|A(x)|=\delta(x)`$; and if $`x\in X_i`$, then $`A(x)=\{i\}`$, since by (9) no vertex of $`R_x`$ is in $`X_i`$.

**Lemma 7.** *For $`x\neq x'`$ in $`L^*`$, $`|A(x)\cap A(x')|`$ is $`1`$ if $`x'\in M(x)`$, and $`0`$ otherwise.*
*Proof.* (i) Let $`x'\in X_i`$, so $`A(x')=\{i\}`$. By (5), $`v_x`$ has exactly one neighbour in $`D_{x'}`$. It is low, so it is in $`\{x\}\cup R_x`$; and $`D_{x'}\cap L_1=X_i`$. If $`i\notin A(x)`$, it is the vertex of $`R_x`$ in $`X_i`$, so $`x\notin M(x')`$. If $`i\in A(x)`$, no vertex of $`R_x`$ is in $`D_{x'}`$, so it is $`x`$, and $`x\in M(x')`$.
(ii) Let $`x'\in Z_1`$. Then $`v_x`$ is not adjacent to $`x'`$, so $`|N(v_x)\cap M(x')|=\delta(x')`$ by (2). As $`g_0(x')>0`$, $`M(x')\subseteq L`$ by (4), so $`N(v_x)\cap M(x')\subseteq\{x\}\cup R_x`$. By (i) for the pair $`(x',y)`$, a vertex $`y\in R_x`$ is in $`M(x')`$ if and only if the index of its class is in $`A(x')`$. The classes met by $`R_x`$ are those with index not in $`A(x)`$, so $`R_x`$ contributes $`|A(x')\setminus A(x)|`$. As $`|A(x')|=\delta(x')`$, $`x`$ contributes $`|A(x')\cap A(x)|`$. $`\square`$

## 7. A near-plane

Let $`Y_i=\{x\in L^*:i\in A(x)\}`$, $`i=1,2,3`$. The *points* are the elements of $`V^*`$. The *lines* are the $`n+3=k^2+k+1`$ sets $`N(x)\cap V^*`$ $`(x\in V)`$ and $`Y_1,Y_2,Y_3`$, regarded as an indexed family. Let $`c=3+|Z|`$, so $`3\le c\le3+z_0`$ and $`|V^*|=k^2+k+1-c`$.

*Two points are on exactly one line.* If both are low, this is Lemma 7. If one of them, $`u`$, is full, it is in no $`Y_i`$, and $`M(u)\subseteq Z`$ by (4); so the two points have exactly one common neighbour.
*Each point $`x`$ is on $`k+1`$ lines:* $`k+1-\delta(x)`$ neighbourhoods and $`\delta(x)`$ sets $`Y_i`$.

For each line $`y`$ there is a point off $`y`$: neighbourhoods have at most $`k+1<|V^*|`$ points (there are no high vertices), and $`Y_i`$ contains no point of $`V_0\setminus Z\ne\emptyset`$. The lines joining a point off $`y`$ to the points of $`y`$ are different, so $`|y|\le k+1`$. Let $`\mathrm{def}(y)=k+1-|y|`$, and let $`\mathcal D(y)`$ be the set of lines other than $`y`$ that are disjoint from $`y`$.

* (a′) $`|\mathcal D(y)|=k^2+k-k|y|=k\mathrm{def}(y)`$, since each point of $`y`$ is on $`k`$ other lines and these are different.
* (b′) A point off $`y`$ is on exactly $`\mathrm{def}(y)`$ lines of $`\mathcal D(y)`$.
* (c′) The defects of the $`k+1`$ lines on a point add to $`(k+1)k-(|V^*|-1)=c`$.
* (d′) All defects add to $`(k+1)(k^2+k+1)-(k+1)|V^*|=c(k+1)`$.

By (f), $`c(k+1)<k^2+k+1`$, so some line has defect 0. By (a′) it meets every line. So no line is empty, and by (c′) all defects are at most $`c`$. By (a′) a line of defect 0 is in no $`\mathcal D(y)`$.

## 8. Parallel classes

Let $`\Lambda`$ be the set of lines of defect at least 1, $`\lambda=\sum_\Lambda(\mathrm{def}-1)=c(k+1)-|\Lambda|`$, and $`\tau(p)`$ the number of lines of $`\Lambda`$ on $`p`$. By (c′), $`c-\tau(p)`$ is the sum of $`\mathrm{def}-1`$ over the lines of $`\Lambda`$ on $`p`$; it is non-negative. We compute $`\sum_p(c-\tau(p))`$ twice.
First, $`\sum_p\tau(p)=\sum_\Lambda|y|=(k+1)|\Lambda|-c(k+1)`$, so $`\sum_p(c-\tau)=(k+1)\lambda-(c^2-c)`$.
Second, $`\sum_p(c-\tau)=\sum_\Lambda(\mathrm{def}-1)(k+1-\mathrm{def})=(k+1)\lambda-\sum_\Lambda\mathrm{def}(\mathrm{def}-1)`$.
Hence $`\sum_\Lambda\mathrm{def}(\mathrm{def}-1)=c^2-c`$, and as $`\mathrm{def}-1\le\frac12\mathrm{def}(\mathrm{def}-1)`$, $`\lambda\le\binom c2`$.

Let $`P_1`$ be the set of points on no line of defect at least 2, that is, with $`\tau=c`$. Then $`|V^*\setminus P_1|\le(k+1)\lambda-(c^2-c)\le(k-1)\binom c2`$. By (f), $`|P_1|>k+1`$, so *for each line $`y`$ there is a point of $`P_1`$ off $`y`$.*

Let $`\Lambda_1`$ be the set of lines of defect 1, and for $`y\in\Lambda_1`$ let $`\Pi(y)=\{y\}\cup\mathcal D(y)`$. By (a′) and (b′) this is a partition of $`V^*`$ into $`k+1`$ lines, all in $`\Lambda`$. If $`y'\in\Lambda_1\cap\Pi(y)`$, all other members of $`\Pi(y)`$ are disjoint from $`y'`$, so $`\Pi(y)\subseteq\Pi(y')`$, and the two are equal since both have $`k+1`$ members. So "equal or disjoint" is an equivalence relation on $`\Lambda_1`$. A point $`p\in P_1`$ is on exactly $`c`$ lines of $`\Lambda`$, all in $`\Lambda_1`$. They meet, so they are in different classes. For $`y\in\Lambda_1`$ the member of $`\Pi(y)`$ on $`p`$ is in $`\Lambda`$, so in $`\Lambda_1`$, so in the class of $`y`$. Hence *there are exactly $`c`$ classes, and each $`p\in P_1`$ is on exactly one line of each.* Let $`\Pi_i=\Pi(y)`$ for $`y`$ in class $`i`$, $`1\le i\le c`$.

## 9. A projective plane

*A line $`y`$ is in exactly $`\mathrm{def}(y)`$ of $`\Pi_1,\dots,\Pi_c`$.* This is clear for defect 0, and for defect 1 $`y`$ is only in the partition of its own class. If $`\mathrm{def}(y)\ge2`$, take $`p\in P_1`$ off $`y`$, on the lines $`\ell_1,\dots,\ell_c`$ with $`\ell_i`$ in class $`i`$. By (b′) exactly $`\mathrm{def}(y)`$ lines on $`p`$ miss $`y`$. They are in $`\Lambda`$, so they are among the $`\ell_i`$; and $`\ell_i`$ misses $`y`$ if and only if $`y\in\Pi_i`$.

*$`|\Pi_i\cap\Pi_j|=1`$ for $`i\neq j`$.* Take $`y`$ in class $`i`$; then $`y\notin\Pi_j`$. The $`k`$ points of $`y`$ are on $`k`$ different members of $`\Pi_j`$, so exactly one member of $`\Pi_j`$ misses $`y`$; and a member of $`\Pi_j`$ is in $`\Pi_i=\{y\}\cup\mathcal D(y)`$ if and only if it misses $`y`$.

Add new points $`\zeta_1,\dots,\zeta_c`$, where $`\zeta_i`$ is put on exactly the lines of $`\Pi_i`$. There are now $`k^2+k+1`$ points and $`k^2+k+1`$ lines, each line has $`k+1`$ points, and two points are on exactly one line. So each point is on $`k+1`$ lines, and a line meets each of the other $`(k+1)k`$ lines exactly once. This is a projective plane of order $`k`$.

## 10. The plane has a polarity with few absolute points

Order the lines as $`N(x)`$, $`x\in V^*`$, followed by the other $`c`$ lines ($`N(x)`$ for $`x\in Z`$, and $`Y_1,Y_2,Y_3`$). Order the points as $`V^*`$ in the same order, followed by $`\zeta_1,\dots,\zeta_c`$. With rows for points the incidence matrix is

```math
\mathcal I=\begin{pmatrix}A_0&E_0\\ G_0&D_0\end{pmatrix},
```

where $`A_0`$ is the adjacency matrix of $`G`$ on $`V^*`$, a symmetric matrix with zero diagonal. In a projective plane $`\mathcal I\mathcal I^T=\mathcal I^T\mathcal I=kI+J`$. The upper left blocks give $`E_0E_0^T=G_0^TG_0`$. So the $`c`$ columns of $`E_0`$ and the $`c`$ rows of $`G_0`$, as subsets of $`V^*`$, cover the same pairs of $`V^*`$, each at most once. By (f) these sets have size at least $`k+1-c>c`$: a line has at most $`c`$ new points, and a new point is on at most $`c`$ of the last $`c`$ lines.

*Each column set $`\mathcal K`$ is contained in a row set.* If not, let $`\mathcal R`$ be the matrix of the $`c`$ rows of $`G_0`$ restricted to $`\mathcal K`$. Each pair in $`\mathcal K`$ is in exactly one row, and each $`p\in \mathcal K`$ is in $`r_p\ge2`$ rows (a single row would contain all of $`\mathcal K`$). So $`\mathcal R^T\mathcal R=J+\mathrm{diag}(r_p-1)`$ is positive definite, and $`c\ge\mathrm{rank}\mathcal R=|\mathcal K|>c`$, a contradiction.

In the same way each row set is contained in a column set. So $`\mathcal K\subseteq \mathcal K'\subseteq \mathcal K''`$ with a row set $`\mathcal K'`$ and a column set $`\mathcal K''`$. $`\mathcal K`$ and $`\mathcal K''`$ share two points, so they are the same column, and $`\mathcal K=\mathcal K'`$. Different columns are different sets, and likewise for rows. So after renumbering the $`\zeta_i`$ we have $`G_0=E_0^T`$.

The upper right blocks of $`\mathcal I\mathcal I^T`$ and $`\mathcal I^T\mathcal I`$ give $`A_0E_0+E_0D_0^T=J=A_0E_0+E_0D_0`$, so $`E_0(D_0-D_0^T)=0`$. The $`c\times c`$ matrix $`E_0^TE_0`$ has diagonal entries larger than $`c`$ and off-diagonal entries 0 or 1, so it is strictly diagonally dominant and nonsingular. Hence $`D_0=D_0^T`$ and $`\mathcal I`$ is symmetric. Exchanging the $`i`$-th point and the $`i`$-th line is therefore a polarity. Its absolute points correspond to the ones on the diagonal of $`\mathcal I`$. $`A_0`$ has none there, so there are at most $`c<k+1`$ of them. This contradicts the following theorem and proves Theorem 2. $`\blacksquare`$

**Theorem (R. Baer, *Polarities in finite projective planes*, Bull. Amer. Math. Soc. 52 (1946), 77–93).** *A polarity of a finite projective plane of order $`k`$ has at least $`k+1`$ absolute points.*

*Proof for odd $`k`$, for completeness.* Write $`p'`$ for the polar line of $`p`$; $`p`$ is absolute if $`p\in p'`$. If $`p`$ is absolute, $`p`$ is the only absolute point on $`p'`$: if $`q\in p'`$ is absolute, then $`p,q`$ are both on $`p'`$ and on $`q'`$, so $`p=q`$. If $`y=a'`$ with $`a\notin y`$, then $`p\mapsto p'\cap y`$ is an involution on the $`k+1`$ points of $`y`$ whose fixed points are the absolute points on $`y`$; so their number is even. The symmetric incidence matrix satisfies $`\mathcal I^2=kI+J`$, so its eigenvalues are $`k+1`$ (once) and $`\pm\sqrt k`$, and the number of absolute points is $`\mathrm{tr}\mathcal I=k+1+m\sqrt k`$ with an integer $`m`$. This is not 0: if $`\sqrt k`$ is irrational then $`m=0`$; if $`\sqrt k`$ is an integer, it is larger than 1 and does not divide $`k+1`$. So there is an absolute point $`p`$. Each of the $`k`$ lines on $`p`$ other than $`p'`$ is the polar of a non-absolute point (an absolute line $`q'\ni p`$ has $`q`$ as its only absolute point, so $`q=p`$). So it contains an even number of absolute points, hence one besides $`p`$. This gives at least $`k+1`$ absolute points. $`\square`$

## Standard facts used

Cauchy's inequality; the relations $`\mathcal I\mathcal I^T=\mathcal I^T\mathcal I=kI+J`$ for a projective plane of order $`k`$, and the fact that an incidence structure with $`k^2+k+1`$ points and lines, $`k+1`$ points on each line and exactly one line on any two points is such a plane (e.g. D. R. Hughes and F. C. Piper, *Projective Planes*, Springer, 1973); nonsingularity of strictly diagonally dominant matrices; Baer's theorem, proved above in the case needed.
