# A bound on the multicolour Ramsey number of the 4-cycle

**Status.** This is a complete proof written out in full. It has not been peer reviewed, and no human expert has read it. Worked out with the help of an AI assistant.

$`R_k(C_4)`$ denotes the least $`n`$ such that every colouring of the edges of $`K_n`$ with $`k`$ colours has a monochromatic 4-cycle. The classical bound is $`R_k(C_4)\le k^2+k+1`$ (Chung and Graham, 1975).

## Main result

**Theorem A.** Let $`(c,k_0)`$ be a row of the table below. For every integer $`k\ge k_0`$,

```math
R_k(C_4)\;\le\; k^2+k+1-\left\lfloor c\,k^{3/5}\right\rfloor .
```

| $`c`$ | $`k_0`$ (Theorem A holds for $`k\ge k_0`$) | $`k_1`$: $`\lfloor c k^{3/5}\rfloor>\lfloor\sqrt k/3\rfloor`$ for all $`k\ge k_1`$ | this row improves on $`k^2+k+1-\lfloor\sqrt k/3\rfloor`$ for all $`k\ge`$ |
|---|---|---|---|
| $`1/100`$ | $`10^{4}`$ | $`1.7\cdot 10^{15}`$ | $`1.7\cdot 10^{15}`$ |
| $`347/5000`$ | $`6.7\cdot 10^{6}`$ | $`6.7\cdot 10^{6}`$ | $`6.7\cdot 10^{6}`$ |
| $`1/11`$ | $`10^{10}`$ | $`4.6\cdot 10^{5}`$ | $`10^{10}`$ |
| $`1/10`$ | $`10^{11}`$ | $`1.9\cdot 10^{5}`$ | $`10^{11}`$ |
| $`3/20`$ | $`10^{16}`$ | $`4.6\cdot 10^{3}`$ | $`10^{16}`$ |
| $`1/5`$ | $`10^{40}`$ | $`5.6\cdot 10^{2}`$ | $`10^{40}`$ |

In the third column $`k_1`$ is the least number (rounded up to two digits) with $`c\,k_1^{3/5}-\sqrt{k_1}/3\ge 1`$. This difference is increasing where $`k^{1/10}>5/(18c)`$, and it is positive only where $`k^{1/10}>1/(3c)`$; so it is $`\ge 1`$ for all $`k\ge k_1`$, and $`\lfloor c k^{3/5}\rfloor>\lfloor \sqrt k/3\rfloor`$ there.

**Headline.** For every $`k\ge 6.7\cdot 10^{6}`$,

```math
R_k(C_4)\;\le\; k^2+k+1-\left\lfloor \tfrac{347}{5000}\,k^{3/5}\right\rfloor\;<\;k^2+k+1-\left\lfloor \sqrt k/3\right\rfloor ,
```

and for every $`k\ge 10^{10}`$ the constant $`347/5000`$ may be replaced by $`1/11`$.

**Relation to earlier work.**

*Any parity.* J. Davies, *Completing rectangle-free arrays to projective planes* (preprint, 18 December 2026, https://hexagonmath.org/pdf/2612.04037), states a completion theorem (its Theorem 5) which, together with Baer's theorem, would give $`R_k(C_4)\le k^2+k+1-\lfloor\sqrt k/3\rfloor`$ for $`k\ge 9`$. This comparison is a remark only: the preprint has not been peer reviewed, its Theorem 5 has not been checked here, and nothing in this paragraph is used in the proof of Theorem A. (The Ramsey bound is not stated in that paper; a sketch of how it follows: if $`G`$ has no 4-cycle, $`n=k^2+k+1-t`$ vertices, $`\sigma(G)\le t(k+1)`$ and $`9t^2\le k`$, its adjacency matrix has at least $`(k+1)(k^2+k+1-2t)`$ ones, so by Theorem 5 it completes uniquely to a plane of order $`k`$; by uniqueness the completion can be numbered symmetrically, as in (iii) of Section 8, and at most $`t+t^2<k+1`$ points are absolute, namely the $`t`$ new points and the at most $`t^2`$ filled old cells.) The present proof follows the same overall route — a colour class with few missing degrees is shown to be the polarity graph of a projective plane with fewer than $`k+1`$ absolute points, contradicting Baer's theorem — but allows a deficiency of order $`k^{3/5}`$ instead of $`k^{1/2}`$. For $`k\ge 6.7\cdot10^6`$ the bound of Theorem A (row $`c=347/5000`$) is the stronger one. For $`9\le k<6.7\cdot 10^6`$ the bound $`k^2+k+1-\lfloor\sqrt k/3\rfloor`$ is at least as strong as ours wherever ours applies: only the row $`c=1/100`$ applies there, and $`k^{1/10}<100/3`$ gives $`k^{3/5}/100<\sqrt k/3`$.

*Even $`k`$.* For even $`k`$ a stronger bound is claimed in [EV] (*An upper bound for the multicolour Ramsey number $`R_k(C_4)`$, $`k`$ even*; also not peer reviewed): $`R_k(C_4)\le k^2+k+1-\lfloor c\,k^{2/3}\rfloor`$ for even $`k`$, with $`c=1/8`$ for all even $`k`$, $`c=1/2`$ for $`k\ge 404`$ and $`c=9/10`$ for $`k\ge 10^8`$. The bound claimed there is at least as strong as Theorem A for every even $`k`$ to which Theorem A applies, since $`\tfrac12k^{2/3}>\tfrac15k^{3/5}`$. Its proof uses that $`k`$ is even; what Theorem A adds concerns odd $`k`$.

*Limit of the method.* Section 7 of [EV] also claims that Theorem B below, the statement about a single colour, is false at $`t=k^{2/3}+k^{1/3}+1`$ for $`k=8^m`$; the graph given there is claimed even to satisfy $`\sigma\le tn/k`$. If so, no argument that uses a single colour only through $`\sigma`$ gives a saving of larger order than $`k^{2/3}`$ for all $`k`$. Between $`k^{3/5}`$ and $`k^{2/3}`$ the question is open here for odd $`k`$. Nothing from [EV] is used in the proof of Theorem A.

**Cited result.** *Baer's theorem* (R. Baer, Polarities in finite projective planes, Bull. Amer. Math. Soc. 52 (1946), 77–93): every polarity of a finite projective plane of order $`k`$ has at least $`k+1`$ absolute points. It holds for every order $`k`$, so no parity condition enters. No other external result is used.

Theorem A follows from Theorem B, the main statement.

**Theorem B.** Let $`(c,k_0)`$ be a row of the table, $`k\ge k_0`$ and $`t`$ an integer with $`1\le t\le c\,k^{3/5}`$. Every graph $`G`$ without 4-cycles on $`n=k^2+k+1-t`$ vertices satisfies

```math
\sigma(G):=\sum_{v}\bigl(k+1-d(v)\bigr)\;>\;t(k+1).
```

*Proof of Theorem A from Theorem B.* Put $`t=\lfloor c k^{3/5}\rfloor`$; $`t\ge 1`$ since $`c\,k_0^{3/5}\ge 1`$ in every row. Colour the edges of $`K_n`$ with $`k`$ colours, $`n=k^2+k+1-t`$, and let $`d_i(v)`$ be the degree of $`v`$ in colour $`i`$. At each vertex $`\sum_i (k+1-d_i(v)) = k(k+1)-(n-1)=t`$. Summing over $`v`$, $`\sum_i\sigma(G_i)=tn`$, so some colour has $`\sigma(G_i)\le tn/k=t(k+1)-t(t-1)/k\le t(k+1)`$. By Theorem B, $`G_i`$ contains a 4-cycle. $`\square`$

Throughout the proof of Theorem B, $`G`$ is a graph without 4-cycles on $`n`$ vertices, $`(c,k_0)`$ is a row, $`k\ge k_0`$, $`1\le t\le c k^{3/5}`$, and we assume

```math
\sigma(G)=t(k+1)-b\quad\text{with } b\ge 0 \qquad \text{(A)}
```

and derive a contradiction. *Codegree:* two distinct vertices have at most one common neighbour (no 4-cycle).

*Use of the conditions.* The proof uses twelve numerical conditions (C1)–(C12), listed in Section 2 and proved in Section 9. Theorem H (Section 4) uses (C1)–(C4). Everything from Section 5 on uses its conclusions, hence (C1)–(C4); each later statement names in brackets the further conditions its own proof uses, apart from those of the lemmas it quotes.

---

## 1. Definitions

Each item uses only earlier items.

**1.1 Numbers.** $`K=k+1`$, $`n=k^2+k+1-t`$, $`T=tK`$, $`A_0=t(k+t)`$, $`\Lambda=t^2(k-t+3)-t`$. Note $`K^2-n=k+t`$.

**1.2 Vertex quantities.** $`V`$ is the vertex set of $`G`$, $`d(v)`$ the degree, $`\mathrm{codeg}(v,w)`$ the number of common neighbours of $`v\ne w`$ (so $`\le 1`$). For a real number $`x`$, $`x^+=\max(x,0)`$ and $`x^-=\max(-x,0)`$. $`\delta(v)=K-d(v)`$. $`L,F,H`$ are the sets of vertices with $`\delta>0`$, $`=0`$, $`<0`$ (*low, full, high*); $`D_2=\{\delta\ge 2\}`$. $`N(v)`$ is the neighbourhood, $`N_L(v)=N(v)\cap L`$, $`S(v)=\sum_{w\in N(v)}\delta(w)`$, $`s(v)=S(v)-t`$.
Two distinct vertices *meet* if they have a common neighbour; by codegree it is unique and is called the *hub* of the pair.
$`M(v)`$ is the set of vertices $`w\ne v`$ that do not meet $`v`$ ($`w`$ may be adjacent to $`v`$); $`m(v)=|M(v)|`$; the relation is symmetric.
A *clique* is a vertex set no two of whose members meet. $`V_0=\{v:\delta(v)=0,\ m(v)=0\}`$, $`W=V\setminus V_0`$, $`X=\bigcup_{p\in F}M(p)`$.
For a vertex $`z`$: $`\mathrm{pos}(z)=\sum_{x\in N(z)}s(x)^+`$, $`\mathrm{neg}(z)=\sum_{y\in N_L(z)}s(y)^-`$, $`\mathrm{fm}(z)=|M(z)\cap F|`$.

**1.3 Global sums.** $`l=|L|`$, $`P=\sum_L\delta`$, $`E=\sum_L(\delta-1)=P-l`$, $`Y_\Sigma=\sum_L(\delta-1)(\delta-2)`$, $`\Sigma_2=\sum_L\delta^2=P+2E+Y_\Sigma`$.
For $`u\in L`$: $`a(u)=|N_L(u)|-t+1`$, $`e(u)=\sum_{w\in N_L(u)}(\delta(w)-1)\ge 0`$; $`\mathrm{sig}=\sum_L e`$.
For $`h\in H`$: $`j(h)=-\delta(h)\ge 1`$, $`f(h)`$ = number of neighbours of $`h`$ outside $`L`$. $`Q=\sum_H j`$, $`r=|H|\le Q`$.
$`S_{LL}=\sum_{u\in L}\sum_{w\in N_L(u)}\delta(w)`$. $`B=\sum_{v\in F\cup H}m(v)`$, $`B''=\sum_{v\in F\cup H}|M(v)\cap L|\le B`$.
$`\nu=E+b-Q`$, $`\omega=E+Q`$, $`S_0=E+b+Q`$. Since $`\sigma=P-Q`$: $`P=T-b+Q`$ and $`l=T-\nu`$.
$`\mathrm{val}(v)=|N_L(v)|-t-j(v)`$ on $`H`$, $`=|N_L(v)|-t`$ on $`F`$, $`=a(v)`$ on $`L`$; $`c_1=\sum_V\mathrm{val}`$, $`\mu=c_1/n`$.

**1.4 Numerical parameters.** The row fixes six positive constants $`\alpha,\beta,\gamma,\epsilon,\theta,\zeta`$ (Section 9). Put

```math
A^*=\tfrac{k^2}{4},\quad G_0=n(k+1-4t),\quad d_1=G_0-2KA^*,\quad M_1=\tfrac{n\Lambda}{d_1},\quad d_2=G_0-2KA_0,\quad M_2=\tfrac{n\Lambda}{d_2},
```
```math
\mu_1=\tfrac{A_0+(K+1)M_2}{n},\quad N_1=\sqrt{T\Lambda}+T\mu_1,\quad \bar B=t^2+T+N_1,\quad \Psi=T+\bar B,\quad \bar\Lambda'=\bigl(\sqrt{\Lambda}+\mu_1\sqrt{T}\bigr)^2,
```
```math
D_1=\gamma\sqrt k,\quad s_1=\beta\,(t+t^{3/2}),\quad \kappa_0=\alpha k,\quad \bar X=\tfrac{2\Psi}{K-D_1}+1+\tfrac{M_2}{D_1-1},
```
```math
\bar\Lambda''=\bigl(\sqrt\Lambda+(1+\mu_1)\sqrt T\bigr)^2,\quad \bar E_1=\epsilon k,\quad \Psi'=\bar E_1+\bar B,\quad g=\sqrt{2\Psi'},\quad d_0=\theta k,\quad Z_0=\zeta k^2,\quad \kappa=\tfrac{Z_0-k}{k-1}.
```

Two similar groups of numbers, the first belonging to $`\kappa_0`$ (used in Lemma 5.5), the second to $`\kappa`$ (used in Lemma 7.3):

```math
a_1=\tfrac{2M_2}{\kappa_0},\quad \beta_1=\tfrac{4M_2}{\kappa_0^2},\quad \mathcal A_1=5t\,a_1+\beta_1t(6t+s_1),\quad \mathcal B_1=\beta_1t\sqrt{\bar\Lambda''},
```
```math
\bar R=\frac{\bar\Lambda''\mathcal A_1+\sqrt{(\bar\Lambda''\mathcal A_1)^2+(\kappa_0-2t)^2\,\bar\Lambda''\,(\mathcal B_1^2+2\beta_1t\bar B)}}{(\kappa_0-2t)^2},
```
```math
a_2=\tfrac{2M_2}{\kappa}+\tfrac{t\sqrt{2M_2}}{\kappa},\quad \beta_2=\tfrac{4M_2}{\kappa^2},\quad \mathcal A_2=5t\,a_2+\beta_2t(6t+s_1),\quad \mathcal B_2=\beta_2t\sqrt{\bar\Lambda''},
```
```math
\bar D=\frac{\bar\Lambda''\mathcal A_2+\sqrt{(\bar\Lambda''\mathcal A_2)^2+(\kappa/2)^2\,\bar\Lambda''\,(\mathcal B_2^2+2\beta_2t\bar B)}}{(\kappa/2)^2}.
```

So $`\bar R`$ is the largest root of $`(\kappa_0-2t)^2x^2-2\bar\Lambda''\mathcal A_1x-\bar\Lambda''(\mathcal B_1^2+2\beta_1t\bar B)`$, and $`\bar D`$ that of the same polynomial with $`\kappa/2`$ for $`\kappa_0-2t`$ and index 2 for index 1.

**1.5 Exceptional sets, in this order.**
- $`B_5=\{v:|N_L(v)|\ge 5t\}`$; $`S_{hi}=\{v\in L: s(v)>s_1\}`$; $`D_h=\{v:\delta(v)>D_1\}`$; $`E_0=X\cup B_5\cup S_{hi}\cup D_h`$.
- $`\mathrm{Rich}=\{x\notin E_0:\ \delta(x)=1,\ |M(x)\cap D_2|\ge\kappa_0\}`$ (the threshold $`\kappa_0`$ is a fixed number).
- $`E_1=E_0\cup\mathrm{Rich}`$; $`F_1=\{v\in F: m(v)\ge 1\}`$.
- $`\mathrm{Bad}=\{w\notin E_1:\ |N(w)\cap(E_1\cup F_1)|\ge g\}`$; $`E^*=E_1\cup\mathrm{Bad}`$; $`P_0=V\setminus E^*`$.
- *Test vertices:* $`Z=\{z\in V_0: z\notin E^*,\ N(z)\cap E^*=\emptyset\}`$; $`\mathrm{td}(w)=|N(w)\cap Z|`$ (the *test degree*).

*No circularity:* Rich is defined from $`E_0`$ and the number $`\kappa_0`$; $`E^*`$ from $`E_1`$; $`d_0,Z_0`$ are numbers. Lemma 5.5 proves $`|E_1|\le\bar E_1`$, Lemma 5.6 proves $`\mathrm{td}>d_0`$ on $`P_0`$, Lemma 5.7 proves $`|Z|\ge Z_0`$; $`d_0`$ is never used to define a set.

**1.6 C-sets and members.** $`x`$ is *ordinary* if $`x\in P_0`$ and $`\delta(x)=1`$. For ordinary $`x`$: $`C_x=(\{x\}\cup M(x))\cap P_0`$ (the *C-set* of $`x`$).
A *violating pair* is $`(x,i)`$ with both ordinary, $`x\in M(i)`$ and $`C_x\ne C_i`$. $`\Omega`$ is the set of ordinary vertices lying in a violating pair.
$`\mathcal C`$ is the set of distinct C-sets (its elements are *members*). For $`x\in P_0`$: $`\mathrm{mem}(x)`$ = number of members containing $`x`$, $`\mathrm{def}(x)=\delta(x)-\mathrm{mem}(x)`$, $`U_x=(M(x)\cap P_0)\setminus\bigcup\{C\in\mathcal C: x\in C\}`$. $`\varphi=t-|\mathcal C|`$.

## 2. The numerical conditions

The following conditions are used in the proof; Section 9 proves them for every row of the table, every $`k\ge k_0`$ and every $`1\le t\le c k^{3/5}`$.

- (C1) $`k+1-4t>0`$, $`A_0\le A^*`$, $`d_1>0`$.
- (C2) $`n-k^2/\eta\le A^*+T`$, where $`\rho=1+T/A^*`$, $`\xi=t+1+(t(t+1)k+2t^2)/A^*`$, $`\eta=\rho^2+k\xi/A^*`$.
- (C3) $`M_1\le A_0`$ and $`d_2>0`$.
- (C4) $`n-W_1>K+M_2+1`$, where $`W_1=2l^*+M_2+t^2+\sqrt{l^*\Lambda}+l^*\mu_1`$, $`l^*=T+M_2`$.
- (C5) $`D_1\ge 2`$, $`K-D_1>0`$, $`(K-D_1)^2\ge 2\Psi`$, $`4t>\mu_1`$.
- (C6) $`\kappa_0>2t`$, $`\kappa_0^2\ge 2M_2(1+t)`$, and $`\bar X+\Lambda/(4t-\mu_1)^2+\bar B/s_1+M_2/(D_1-1)+\bar R\le\bar E_1`$.
- (C7) $`K-D_1-5t-3g-2-\bar E_1\ge d_0`$.
- (C8) $`n-\Psi-(k+2)(\bar E_1+g+1)\ge Z_0`$ and $`Z_0>k+2`$.
- (C9) $`d_0>2\kappa_0`$ and, with $`w_0=d_0-\kappa_0`$ and $`\Gamma_0=10t^2+\bar\Lambda'/w_0`$,

```math
w_0^2>(1+t)\,\Gamma_0+2t(6t+s_1)+2t\Bigl(5t^2+\sqrt{\Gamma_0\,\bar\Lambda'/w_0}\Bigr)+\frac{2(2K+\bar X)\bar B}{w_0}.
```

- (C10) $`Z_0/k-\kappa_0>D_1^2+t+2s_1`$, and $`Z_0/k+d_0-2>k-1+t+2s_1+(D_1-1)^2`$.
- (C11) $`\kappa>4t`$, $`\kappa^2\ge 2M_2t`$, and $`(k-1)\bigl(8tM_2/\kappa+\bar D\bigr)<Z_0`$.
- (C12) $`2(t+\bar E_1+g+1)<k+1`$.

(In (C6) the term $`M_2/(D_1-1)`$ is already contained in $`\bar X`$; it is counted twice only for simplicity.)

---

## 3. Identities and local inequalities

These hold in every graph without 4-cycles; (A) is not used unless said.

**(T1)** $`m(v)=k\,\delta(v)+S(v)-t`$.

*Proof.* By codegree, each vertex $`w\ne v`$ meeting $`v`$ is counted exactly once in $`\sum_{u\in N(v)}(d(u)-1)=k\,d(v)-S(v)`$ (here $`\sum_{u\in N(v)}d(u)=K d(v)-S(v)`$). So $`n-1-m(v)=k\,d(v)-S(v)=kK-k\delta(v)-S(v)`$, and $`n-1-kK=-t`$. $`\square`$

In particular a full $`v`$ has $`m(v)=s(v)\ge 0`$, and $`v\in V_0`$ has $`S(v)=t`$.

**(T2)** For $`u\ne v`$: $`|N(v)\cap M(u)|-|N(u)\cap M(v)|=(\delta(u)-\delta(v))(1-A_{uv})`$, where $`A`$ is the adjacency matrix.

*Proof.* By codegree $`A^2=\Delta+J-I-\mathsf M`$, where $`\Delta`$ is the diagonal matrix of degrees, $`J`$ the all-ones matrix and $`\mathsf M`$ the 0/1 matrix of the relation $`M`$. Since $`A`$ commutes with $`A^2`$ and $`I`$, $`A\mathsf M-\mathsf MA=A\Delta-\Delta A+AJ-JA`$, whose $`(u,v)`$ entry is $`A_{uv}(d(v)-d(u))+d(u)-d(v)=(d(u)-d(v))(1-A_{uv})`$. Also $`(A\mathsf M)_{uv}=|N(u)\cap M(v)|`$ and $`(\mathsf MA)_{uv}=|M(u)\cap N(v)|`$. With $`d=K-\delta`$ this is the claim. $`\square`$

**(F2)** If $`v\in V_0`$ and $`x\ne v`$, then $`|N(v)\cap M(x)|=\delta(x)(1-A_{xv})`$. [(T2) with $`M(v)=\emptyset`$, $`\delta(v)=0`$.]

**(F1)** A vertex $`x\in X`$ has no neighbour in $`V_0`$. [Let $`x\in M(p)`$, $`p`$ full, and suppose $`v\in N(x)\cap V_0`$. Then $`v\ne p`$ ($`M(v)`$ is empty, $`M(p)`$ is not), and $`v`$ is not adjacent to $`p`$ (else $`v`$ is a common neighbour of $`x,p`$). (T2) for $`v,p`$ gives $`|N(v)\cap M(p)|=|N(p)\cap M(v)|=0`$, but $`x`$ lies in the left set.]

**(S1)** $`\sum_V m=(2k+1)\sigma-\sum_V\delta^2-tn`$. [Sum (T1); $`\sum_V S=\sum_w d(w)\delta(w)=K\sigma-\sum\delta^2`$.]

**(T3)** $`B+S_{LL}+\Sigma_2+\sum_H jf=t(k+t)-Kb+Q+tl`$.

*Proof.* $`\sum_L S(u)=S_{LL}-\sum_H j(h)|N_L(h)|`$ (the high neighbours of $`u`$ contribute $`-j`$). By (T1), $`\sum_L m=kP+S_{LL}-\sum_H j|N_L(h)|-tl`$. Now $`\sum_V m=\sum_L m+B`$ and $`\sum_V\delta^2=\Sigma_2+\sum_H j^2`$. Insert into (S1) with $`\sigma=P-Q`$:

```math
B+S_{LL}+\Sigma_2=(k+1)P-(2k+1)Q-\textstyle\sum_H j^2+\sum_H j|N_L(h)|-tn+tl .
```

Now $`|N_L(h)|=d(h)-f(h)=K+j-f`$, so $`\sum_H j|N_L(h)|=KQ+\sum_H j^2-\sum_H jf`$; and $`KP=KT-Kb+KQ`$, $`KT-tn=t(K^2-n)=t(k+t)`$. Collecting gives the claim. $`\square`$

**(T4)** $`B=t^2-t-kb+\sum_L(1-a)-\mathrm{sig}-2E-Y_\Sigma-\sum_H jf`$.
[$`S_{LL}=\sum_L|N_L(u)|+\mathrm{sig}=tl-\sum_L(1-a)+\mathrm{sig}`$, $`\Sigma_2=P+2E+Y_\Sigma`$, $`P=T-b+Q`$; insert in (T3) and use $`T=tk+t`$.]

**(PAIR)** $`\sum_V\mathrm{val}^2+2\,\mathrm{sig}+Y_\Sigma+(B-B'')+(k+3)E+(k+2t)b+(k+1-4t)Q=\nu^2+\Lambda`$, and $`c_1=A_0-K\nu-\omega`$.

*Proof.* $`\sum_V|N_L(v)|=\sum_L d=Kl-P`$, so $`c_1=Kl-P-tn+l-Q`$; with $`l=T-\nu`$ and $`P=T-b+Q`$ this is $`t(k+t)-(K+1)\nu+b-2Q`$, which equals $`A_0-K\nu-\omega`$ because $`(-(K+1)\nu+b-2Q)-(-K\nu-E-Q)=-\nu+b-Q+E=0`$.

Ordered pairs of distinct low vertices either meet (then both lie in $`N_L(\text{hub})`$) or do not:
$`l^2-l=\sum_L|M(u)\cap L|+\sum_V(|N_L(v)|^2-|N_L(v)|)`$, and $`\sum_L|M(u)\cap L|=\sum_L m-B''`$ (symmetry of $`M`$).
Write $`|N_L|^2=\mathrm{val}^2+2t|N_L|-t^2`$ on $`F`$, $`=\mathrm{val}^2+2(t-1)|N_L|-(t-1)^2`$ on $`L`$, $`=\mathrm{val}^2+2(t+j)|N_L|-(t+j)^2`$ on $`H`$. Then

```math
\textstyle\sum_V|N_L|^2=\sum\mathrm{val}^2+2t(Kl-P)-2(S_{LL}-\mathrm{sig})+2\sum_H j|N_L(h)|-t^2n+(2t-1)l-2tQ-\sum_H j^2 .
```

With $`\sum_L m=kP+S_{LL}-\sum_H j|N_L(h)|-tl`$ (proof of (T3)) the pair count reads
$`l^2-l=kP+S_{LL}-\sum_H j|N_L(h)|-tl-B''+\sum_V|N_L|^2-(Kl-P)`$. Inserting $`\sum_V|N_L|^2`$:

```math
\textstyle l^2-l=(K-2t)P-S_{LL}-B''+\sum\mathrm{val}^2+2\mathrm{sig}+\bigl[\sum_H j|N_L(h)|-\sum_H j^2\bigr]+(2tK+t-1-K)l-t^2n-2tQ .
```

Here $`\sum_H j|N_L(h)|-\sum_H j^2=KQ-\sum_H jf`$, and by (T3) $`-S_{LL}-\sum_H jf=-A_0+Kb-Q-tl+B+\Sigma_2`$. Hence

```math
\textstyle l^2+K(1-2t)l=\sum\mathrm{val}^2+2\mathrm{sig}+(B-B'')+\Sigma_2+(K-2t)P-A_0+Kb+(k-2t)Q-t^2n ,
```

and with $`\Sigma_2=P+2E+Y_\Sigma`$:

```math
\textstyle \sum\mathrm{val}^2+2\mathrm{sig}+(B-B'')+Y_\Sigma+2E+(K+1-2t)P-A_0+Kb+(k-2t)Q-t^2n=l^2+K(1-2t)l .
```

Substitute $`l=T-\nu`$ on the right and $`P=T-b+Q`$ on the left. As $`2T=2tK`$, the terms linear in $`\nu`$ on the right are $`-(2T+K-2tK)\nu=-K\nu=-K(E+b-Q)`$. Collecting, the coefficients of $`E,b,Q`$ are $`k+3,\ k+2t,\ k+1-4t`$, and the constant is $`T^2-2tKT-T+2tT+A_0+t^2n=-t^2(K^2-n)-tK+2t^2K+t(k+t)=t^2(k-t+3)-t=\Lambda`$. $`\square`$

**(ID-M)** For every $`x`$: $`\sum_{w\in M(x)}(\delta(w)-1)=\delta(x)(t-\delta(x))-b-s(x)-\sum_{u\in N(x)}s(u)`$ (under (A)).

*Proof.* Each $`w\ne x`$ meeting $`x`$ lies in $`N(u)`$ for exactly one $`u\in N(x)`$, and $`x`$ lies in every $`N(u)`$. So $`\sigma=\delta(x)+\sum_{M(x)}\delta+\sum_{u\in N(x)}S(u)-d(x)\delta(x)`$, and $`\sum_{N(x)}S=d(x)t+\sum_{N(x)}s`$. With $`\sigma=tK-b`$ and $`d(x)=K-\delta(x)`$: $`\sum_{M(x)}\delta=\delta(x)(k+t-\delta(x))-b-\sum_{N(x)}s`$. Subtract $`m(x)=k\delta(x)+s(x)`$. $`\square`$

From here to the end of this section assume $`H=\emptyset`$ (proved in Section 4).

**(EI)** If $`x\ne y`$ meet (hub $`v_0`$), then $`|M(x)\cap M(y)|\le\delta(x)\delta(y)+t+s(x)+s(y)`$.

*Proof.* $`y\notin M(x)`$. A vertex of $`M(x)\setminus M(y)`$ is $`\ne y`$ and meets $`y`$ at exactly one hub $`v\in N(y)`$; conversely every $`w\in N(v)\cap M(x)`$ with $`v\in N(y)`$ lies in $`M(x)\setminus M(y)`$. So $`|M(x)\setminus M(y)|=\sum_{v\in N(y)}|N(v)\cap M(x)|`$. The term $`v=v_0`$ is $`0`$ (every neighbour of $`v_0`$ other than $`x`$ meets $`x`$); the term $`v=x`$ (if $`x\sim y`$) is $`\ge 0`$. Any other $`v\in N(y)`$ is not adjacent to $`x`$ (else $`v,v_0`$ are two common neighbours of $`x,y`$), so by (T2) its term is $`\ge\delta(x)-\delta(v)`$. These $`v`$ number $`d(y)-1-A_{xy}`$ and have $`\delta`$-sum $`S(y)-\delta(v_0)-A_{xy}\delta(x)`$. So $`|M(x)\setminus M(y)|\ge(d(y)-1)\delta(x)-S(y)+\delta(v_0)\ge(k-\delta(y))\delta(x)-S(y)`$. Subtract from $`m(x)`$ given by (T1). $`\square`$

**(EI′)** If $`y\in M(x)`$, then $`|M(x)\cap M(y)|\le k-1+t+s(x)+s(y)+(\delta(x)-1)(\delta(y)-1)`$.

*Proof.* $`y\in N(v)\cap M(x)`$ for every $`v\in N(y)`$, so $`|M(x)\setminus(M(y)\cup\{y\})|=\sum_{v\in N(y)}(|N(v)\cap M(x)|-1)`$. No $`v\in N(y)`$ is adjacent to $`x`$; for $`v\ne x`$ (T2) gives a term $`\ge\delta(x)-\delta(v)-1`$, and for $`v=x`$ the term is $`\ge -1=\delta(x)-\delta(v)-1`$. So $`|M(x)\setminus M(y)|\ge 1+d(y)(\delta(x)-1)-S(y)`$. Subtract from $`m(x)`$ and use $`d(y)=K-\delta(y)`$. $`\square`$

**Counting lemma.** Let $`Y`$ be a vertex set with $`|Y|\le\Psi_0`$, $`\Psi_0>0`$, and $`g'>0`$ with $`g'^2\ge 2\Psi_0`$. Then fewer than $`2\Psi_0/g'+1`$ vertices have at least $`g'`$ neighbours in $`Y`$.

*Proof.* Otherwise take $`m'=\lceil 2\Psi_0/g'\rceil`$ of them. By codegree their neighbourhoods cover at least $`m'g'-m'(m'-1)/2=m'(g'-(m'-1)/2)>(2\Psi_0/g')(g'-\Psi_0/g')=2\Psi_0-2\Psi_0^2/g'^2\ge\Psi_0`$ vertices of $`Y`$ (as $`m'\ge 2\Psi_0/g'`$ and $`m'-1<2\Psi_0/g'`$). Contradiction. $`\square`$

---

## 4. No high vertices, and the second moment

**Theorem H.** Under (A) and (C1)–(C4): (i) $`H=\emptyset`$; (ii) $`E+b\le M_2`$; (iii) with $`c_1=A_0-(K+1)E-Kb`$: $`\sum_V(\mathrm{val}-\mu)^2+2\,\mathrm{sig}\le\Lambda`$; (iv) $`|\mu|\le\mu_1`$.

*Step A: $`l-T\le A^*`$.* If $`Q<A^*`$: $`l-T=-\nu=Q-E-b\le Q<A^*`$. Let $`Q\ge A^*`$. Then $`P\le T+Q\le\rho Q`$. By (T3) (with $`B,S_{LL},\sum jf\ge 0`$), $`\Sigma_2\le t(k+t)+Q+tl\le t(k+t)+tT+(t+1)Q\le\xi Q`$, using $`l\le P\le T+Q`$, $`t(k+t)+tT=t(t+1)k+2t^2`$ and $`Q\ge A^*`$.
For $`h\in H`$, $`m(h)\ge 0`$ and (T1) give $`S(h)\ge kj+t`$, and $`S(h)\le\sum_{w\in N_L(h)}\delta(w)`$. Square and sum over $`H`$. By codegree two low vertices have at most one common neighbour in $`H`$, and $`|N(u)\cap H|\le d(u)\le k`$ for low $`u`$:

```math
\textstyle k^2\sum_H j^2\le\sum_u\delta_u^2|N(u)\cap H|+\sum_{u\ne u'}\delta_u\delta_{u'}\le k\Sigma_2+P^2\le(k\xi/A^*)Q^2+\rho^2Q^2=\eta Q^2 .
```

By Cauchy–Schwarz $`Q^2\le r\sum_H j^2`$, so $`r\ge k^2/\eta`$ and $`l\le n-r\le n-k^2/\eta\le A^*+T`$ by (C2).

*Step B.* Since $`\sum\mathrm{val}^2=\sum(\mathrm{val}-\mu)^2+c_1^2/n`$, (PAIR) with $`Y_\Sigma\ge 0`$, $`B-B''\ge 0`$ dropped and $`k+3,\ k+2t\ge k+1-4t>0`$ (C1) gives

```math
\textstyle\sum(\mathrm{val}-\mu)^2+2\mathrm{sig}+(k+1-4t)S_0+(c_1^2-n\nu^2)/n\le\Lambda .
```

Now $`c_1^2-n\nu^2=(k+t)\nu^2-2K\nu(A_0-\omega)+(A_0-\omega)^2\ge-2K\nu(A_0-\omega)`$. The right side is negative only if $`\nu>0,\ \omega<A_0`$ (then $`\nu\le S_0`$, $`A_0-\omega\le A_0`$) or $`\nu<0,\ \omega>A_0`$ (then $`|\nu|=l-T`$, $`\omega-A_0\le S_0`$). Hence

```math
\textstyle\sum(\mathrm{val}-\mu)^2+2\mathrm{sig}+S_0\Bigl[(k+1-4t)-\frac{2K\max(A_0,\,l-T)}{n}\Bigr]\le\Lambda. \qquad \text{(4.1)}
```

By Step A and $`A_0\le A^*`$ (C1) the bracket is $`\ge d_1/n>0`$, so $`S_0\le M_1`$. Then $`l-T=-\nu\le Q\le S_0\le M_1\le A_0`$ (C3), so the bracket is $`\ge d_2/n>0`$ and

```math
\textstyle\sum(\mathrm{val}-\mu)^2+2\mathrm{sig}\le\Lambda,\qquad S_0\le M_2,\qquad r\le Q\le M_2,\quad l\le P\le T+Q\le T+M_2=l^*. \qquad \text{(4.2)}
```

*Step C: $`H`$ is empty.* By Cauchy–Schwarz and (4.2), $`\sum_L(\mu-a)\le\sqrt{l\Lambda}`$, so $`-\sum_L a\le\sqrt{l\Lambda}+l|\mu|`$. In (T4) drop $`-kb,-\mathrm{sig},-2E,-Y_\Sigma,-\sum jf`$ (all $`\le 0`$): $`B\le t^2-t+l-\sum_L a`$. $`W`$ lies in $`L\cup H\cup\{v\in F:m(v)\ge 1\}`$, and the last set has at most $`B`$ elements. Also $`c_1=A_0-(K+1)E-Kb+kQ`$, so $`|c_1|\le A_0+(K+1)S_0\le A_0+(K+1)M_2`$ and $`|\mu|\le\mu_1`$. Hence $`|W|\le l+r+B\le 2l^*+M_2+t^2+\sqrt{l^*\Lambda}+l^*\mu_1=W_1`$. If $`h\in H`$, then $`|N(h)\cup\{h\}|=K+j+1\le K+M_2+1<n-W_1\le|V_0|`$ (C4), so some $`v\in V_0`$ is neither $`h`$ nor adjacent to $`h`$. (T2) for $`v,h`$: $`|N(v)\cap M(h)|=|N(h)\cap M(v)|+\delta(h)=\delta(h)<0`$ (as $`M(v)=\emptyset`$). Absurd. So $`H=\emptyset`$, $`Q=0`$, and (4.2) gives (ii) and (iii); (iv) was shown. $`\square`$

From now on $`H`$ is empty: every vertex has $`\delta\ge 0`$, low vertices have degree $`\le k`$, $`l\le P=T-b\le T`$, and $`\sigma(G)=P`$.

---

## 5. Sizes of the exceptional sets and the test degree

Throughout Sections 5–7, $`H=\emptyset`$ and Theorem H(ii)–(iv) are used freely.

**Lemma 5.1 (global bounds).** Let $`N_-=\sum_L\max(-a,0)`$. Then
(a) $`N_-\le N_1`$; (b) $`B\le\bar B`$ and $`\sum_L a^++\mathrm{sig}\le\bar B`$; (c) $`S^+:=\sum_L\max(s,0)\le\bar B`$; (d) $`|W|\le\Psi`$ and $`|F_1|\le\bar B`$; (e) $`\Lambda':=\sum_{v\in L}\bigl(\max(|N_L(v)|-t,0)\bigr)^2\le\bar\Lambda'`$; (f) $`|D_2|\le E\le M_2`$.

*Proof.* (a) $`-a\le|a-\mu|+|\mu|`$ when $`a<0`$; Cauchy–Schwarz with Theorem H(iii) gives $`N_-\le\sqrt{l\Lambda}+l\mu_1\le N_1`$ ($`l\le T`$).
(b) (T4) with $`H`$ empty: $`B+\sum_L a^++\mathrm{sig}\le t^2-t+l+N_-\le\bar B`$ (as $`\sum_L(1-a)=l-\sum a^++N_-`$); all three terms are $`\ge 0`$.
(c) On $`L`$, $`S(u)=|N_L(u)|+e(u)`$, so $`s=a-1+e`$ and $`s^+\le a^++e`$.
(d) $`W\subseteq L\cup F_1`$ and $`|F_1|\le B`$. (e) For $`v\in L`$, $`(|N_L(v)|-t)^+=(a-1)^+\le|a-\mu|+|\mu|`$; Minkowski with Theorem H(iii) and $`l\le T`$.
(f) Every vertex of $`D_2`$ contributes $`\ge 1`$ to $`E`$, and $`E\le M_2`$ by Theorem H. $`\square`$

**Lemma 5.2 (sum over a neighbourhood).** Under (A), for every vertex $`z`$: $`\mathrm{pos}(z)\le(\delta(z)+1)t+\mathrm{neg}(z)+\mathrm{fm}(z)`$.

*Proof.* Full vertices have $`s=m\ge 0`$ by (T1), so $`\sum_{N(z)}s^-=\mathrm{neg}(z)`$ and $`\mathrm{pos}(z)=\sum_{N(z)}s+\mathrm{neg}(z)`$. By (ID-M) at $`z`$,

```math
\textstyle\sum_{x\in N(z)}s(x)=\delta(z)(t-\delta(z))-b-s(z)-\sum_{w\in M(z)}(\delta(w)-1).
```

Here $`b\ge 0`$ by (A), and $`-\delta(z)^2\le 0`$; $`-s(z)=t-S(z)\le t`$, as $`S\ge 0`$; and $`\delta-1\ge -1`$ with equality exactly on $`F`$, so $`-\sum_{M(z)}(\delta-1)\le\mathrm{fm}(z)`$. $`\square`$

**Lemma 5.3 (vertices with $`s<0`$).** (a) $`\sum_{z\in L}\mathrm{fm}(z)=B''\le\bar B`$. (b) If $`s(z)<0`$, then $`|N_L(z)|\le S(z)\le t-1`$. (c) $`\sum_{z\in L}(s(z)^-)^2\le\bar\Lambda''`$. (d) $`\sum_{z\in L,\,s(z)<0}\mathrm{neg}(z)^2\le t^2\bar\Lambda''`$. (e) $`\mathrm{neg}(z)\le t|N_L(z)|`$ for every vertex $`z`$.

*Proof.* (a) $`\sum_{z\in L}|M(z)\cap F|=\sum_{p\in F}|M(p)\cap L|=B''\le B`$, since the relation $`M`$ is symmetric; use Lemma 5.1(b). (b) $`\delta\ge 1`$ on $`L`$ and $`\delta\ge 0`$ elsewhere, so $`|N_L(z)|\le S(z)=t+s(z)<t`$. (c) On $`L`$, $`s=a-1+e\ge a-1`$, so $`s^-\le(1-a)^+\le|a-\mu|+1+\mu_1`$; Minkowski with Theorem H(iii) and $`l\le T`$. (d) By Cauchy–Schwarz and (b), $`\mathrm{neg}(z)^2\le|N_L(z)|\sum_{y\in N_L(z)}(s(y)^-)^2\le t\sum_{y\in N_L(z)}(s(y)^-)^2`$. Sum over $`z`$ and exchange the sums: a vertex $`y`$ with $`s(y)<0`$ is counted at most $`|N_L(y)|<t`$ times, by (b). Use (c). (e) $`s\ge -t`$. $`\square`$

**Lemma 5.4 (pieces of $`E_0`$) [(C5)].** $`|X\setminus D_h|<2\Psi/(K-D_1)+1`$ and $`|D_h|\le M_2/(D_1-1)`$, so $`|X|\le\bar X`$; $`|B_5|\le\Lambda/(4t-\mu_1)^2`$; $`|S_{hi}|\le\bar B/s_1`$.

*Proof.* A vertex $`x\in X\setminus D_h`$ has all its $`d(x)\ge K-D_1`$ neighbours in $`W`$ (F1); apply the counting lemma with $`Y=W`$, $`\Psi_0=\Psi`$, $`g'=K-D_1`$ (C5). Each vertex of $`D_h`$ contributes more than $`D_1-1`$ to $`E\le M_2`$. For $`v\in B_5`$, $`\mathrm{val}(v)\ge 4t`$ (on $`F`$ it is $`|N_L|-t`$, on $`L`$ it is $`|N_L|-t+1`$), so $`(\mathrm{val}-\mu)^2\ge(4t-\mu_1)^2`$; use Theorem H(iii) and $`4t>\mu_1`$ (C5). For $`S_{hi}`$ use Lemma 5.1(c). $`\square`$

**Lemma 5.5 (rich vertices) [(C6)].** $`|\mathrm{Rich}|\le\bar R`$. Hence, with Lemma 5.4, $`|E_1|\le\bar E_1`$.

*Proof.* Let $`x\in\mathrm{Rich}`$. As $`x\notin X`$, $`M(x)`$ contains no full vertex (a full $`y\in M(x)`$ gives $`x\in M(y)\subseteq X`$) and no high one, so $`M(x)\subseteq L`$ and $`\sum_{M(x)}(\delta-1)\ge|M(x)\cap D_2|\ge\kappa_0`$. By (ID-M) with $`\delta(x)=1`$, $`b\ge 0`$ and $`s(x)\ge -t`$ ($`S\ge 0`$): $`\sum_{N(x)}s\le t-1-b-s(x)-\kappa_0\le 2t-\kappa_0`$. Full neighbours have $`s=m\ge 0`$, so

```math
\textstyle\sum_{z\in N_L(x)}s(z)^-\ge\kappa_0-2t. \qquad \text{(5.1)}
```

For $`z\in L`$ with $`s(z)<0`$ let $`R_z=N_L(z)\cap\mathrm{Rich}`$ and $`m_z=|R_z|`$; $`m_z<t`$ by Lemma 5.3(b). Only these $`z`$ contribute to (5.1), and all sums over $`z`$ below run over them.

*Claim:* $`m_z\le a_1+\beta_1\,\mathrm{pos}(z)`$. Let $`m_z\ge 1`$. Put $`W'_x=M(x)\cap D_2`$ ($`|W'_x|\ge\kappa_0`$), $`r_w=\#\{x\in R_z: w\in W'_x\}`$ and $`\Sigma_r=\sum_w r_w\ge m_z\kappa_0`$. Two distinct $`x,x'\in R_z`$ meet (hub $`z`$) and have $`\delta=1`$, so by (EI) $`|W'_x\cap W'_{x'}|\le 1+t+s(x)+s(x')`$. Summing over ordered pairs, and as $`\sum_{R_z}s\le\mathrm{pos}(z)`$ and $`\mathrm{pos}(z)\ge 0`$,

```math
\textstyle\sum_w r_w^2\le\Sigma_r+m_z(m_z-1)(1+t)+2(m_z-1)\sum_{x\in R_z}s(x)\le\Sigma_r+m_z^2(1+t)+2m_z\,\mathrm{pos}(z).
```

By Lemma 5.1(f) and Cauchy–Schwarz, and since $`\Sigma^2/(\Sigma+c'')`$ increases in $`\Sigma>0`$ for $`c''\ge 0`$,

```math
\textstyle M_2\ge|D_2|\ge\bigl|\bigcup W'_x\bigr|\ge\Sigma_r^2\big/\sum_w r_w^2\ge m_z^2\kappa_0^2\big/\bigl(m_z\kappa_0+m_z^2(1+t)+2m_z\,\mathrm{pos}(z)\bigr).
```

So $`m_z\bigl(\kappa_0^2-M_2(1+t)\bigr)\le M_2\kappa_0+2M_2\,\mathrm{pos}(z)`$, and $`\kappa_0^2\ge 2M_2(1+t)`$ (C6) gives the claim.

*Count.* Let $`R=|\mathrm{Rich}|`$ and $`Y_1=\sum_z m_z^2`$. Summing (5.1) over Rich, with Cauchy–Schwarz and Lemma 5.3(c):

```math
\textstyle(\kappa_0-2t)R\le\sum_z s(z)^-m_z\le\sqrt{\bar\Lambda''Y_1}. \qquad \text{(5.2)}
```

By the claim and Lemma 5.2, $`Y_1\le\sum_z m_z\bigl(a_1+\beta_1[(\delta(z)+1)t+\mathrm{neg}(z)+\mathrm{fm}(z)]\bigr)`$. In this sum
- $`\sum_z m_z\le\sum_{x\in\mathrm{Rich}}|N_L(x)|\le 5tR`$ (Rich avoids $`B_5`$);
- $`\sum_z m_z\delta(z)\le\sum_{x\in\mathrm{Rich}}S(x)\le R(t+s_1)`$ (Rich lies in $`L`$ and avoids $`S_{hi}`$);
- $`\sum_z m_z\,\mathrm{fm}(z)\le t\sum_{z\in L}\mathrm{fm}(z)\le t\bar B`$ (Lemma 5.3(a), $`m_z<t`$);
- $`\sum_z m_z\,\mathrm{neg}(z)\le\sqrt{Y_1}\;t\sqrt{\bar\Lambda''}`$ (Cauchy–Schwarz and Lemma 5.3(d)).

Hence $`Y_1\le\mathcal A_1R+\beta_1t\bar B+\mathcal B_1\sqrt{Y_1}`$, and $`\mathcal B_1\sqrt{Y_1}\le(\mathcal B_1^2+Y_1)/2`$ gives $`Y_1\le\mathcal B_1^2+2\mathcal A_1R+2\beta_1t\bar B`$. Insert this in the square of (5.2): $`(\kappa_0-2t)^2R^2\le\bar\Lambda''(\mathcal B_1^2+2\beta_1t\bar B+2\mathcal A_1R)`$. As $`\kappa_0>2t`$ (C6), $`R\le\bar R`$. The bound for $`|E_1|`$ is the last part of (C6). $`\square`$

**Lemma 5.6 (test degree) [(C7)].** $`|\mathrm{Bad}|<g+1`$, $`|E^*|<\bar E_1+g+1`$, and $`\mathrm{td}(w)>d_0`$ for every $`w\in P_0`$.

*Proof.* $`|E_1\cup F_1|\le\bar E_1+\bar B=\Psi'`$ (Lemmas 5.5 and 5.1(d)); the counting lemma with $`g'=g`$, $`g^2=2\Psi'`$ gives $`|\mathrm{Bad}|<2\Psi'/g+1=g+1`$.
Let $`w\in P_0`$. Then $`d(w)\ge K-D_1`$ ($`w\notin D_h`$). A neighbour $`v`$ of $`w`$ that is not a test vertex is (i) low: fewer than $`5t`$ of them ($`w\notin B_5`$); or (ii) in $`F_1\cup E_1`$: fewer than $`g`$ ($`w\notin\mathrm{Bad}`$, $`w\notin E_1`$); or (iii) in Bad: at most $`|\mathrm{Bad}|`$; or (iv) full with $`m(v)=0`$, $`v\notin E^*`$ and adjacent to some $`e\in E^*`$: then $`e\ne w`$ and $`v`$ is the hub of $`(w,e)`$, so there is at most one such $`v`$ per $`e`$, at most $`|E^*|`$ in all. ($`H`$ is empty, so these cases cover all non-test neighbours.) Hence $`\mathrm{td}(w)>K-D_1-5t-g-2|\mathrm{Bad}|-\bar E_1\ge d_0`$ by (C7). $`\square`$

**Lemma 5.7 [(C8)].** $`|Z|\ge Z_0`$. [$`|V_0|\ge n-|W|\ge n-\Psi`$; at most $`|E^*|+K|E^*|`$ vertices of $`V_0`$ lie in $`E^*`$ or are adjacent to $`E^*`$; use $`|E^*|<\bar E_1+g+1`$ (Lemma 5.6) and (C8).]

---

## 6. C-sets of ordinary vertices

*Facts.* $`P_0`$ has no high vertex. For ordinary $`i`$, $`C_i`$ contains no full vertex (a full $`y\in M(i)`$ gives $`i\in M(y)\subseteq X\subseteq E^*`$), so its elements are low; those that are not ordinary lie in $`D_2`$; and $`|C_i\cap D_2|\le|M(i)\cap D_2|<\kappa_0`$ because $`i\notin\mathrm{Rich}`$ ($`i\notin E_0`$, $`\delta(i)=1`$). Elements of $`P_0`$ are not in $`S_{hi},D_h,B_5`$: they satisfy $`s\le s_1`$ (if low), $`\delta\le D_1`$ and $`|N_L|<5t`$.

**Lemma 6.1 (test identity).** For ordinary $`i`$ and $`z\in Z`$: $`|N(z)\cap C_i|=1`$.

*Proof.* (T2) for $`i,z`$ ($`\delta(i)=1`$, $`\delta(z)=0`$, $`M(z)=\emptyset`$): $`|N(z)\cap M(i)|=1-A_{iz}`$, and $`|N(z)\cap\{i\}|=A_{iz}`$. Moreover $`N(z)\subseteq P_0`$. $`\square`$

**Lemma 6.2 (separation).** If $`x,y`$ are ordinary and $`C_x\ne C_y`$, then $`|C_x\setminus C_y|>d_0`$ and $`|C_y\setminus C_x|>d_0`$.

*Proof.* Let $`w\in C_y\setminus C_x`$. For each test vertex $`z`$ adjacent to $`w`$: $`N(z)\cap C_y=\{w\}`$ and $`N(z)\cap C_x=\{w_z\}`$ (6.1), with $`w_z\ne w`$ and $`w_z\notin C_y`$. If $`w_z=w_{z'}`$ for $`z\ne z'`$, then $`w,w_z`$ have two common neighbours. So $`|C_x\setminus C_y|\ge\mathrm{td}(w)>d_0`$. If $`C_y\setminus C_x`$ were empty, $`C_x\setminus C_y`$ would be nonempty and the same argument with the roles exchanged would give $`|C_y\setminus C_x|>d_0>0`$. So both differences are nonempty, hence both exceed $`d_0`$. $`\square`$

**Lemma 6.3 (closure).** If $`x\in\Omega`$ and $`y\in C_x`$ is ordinary, then $`y\in\Omega`$.

*Proof.* $`y=x`$ is trivial. If $`C_y\ne C_x`$, then $`(y,x)`$ is violating ($`y\in M(x)`$). If $`C_y=C_x`$: let $`(x,i)`$ be violating; then $`i\in C_x=C_y`$ and $`i\ne y`$ (as $`C_i\ne C_x=C_y`$), so $`i\in M(y)`$ and $`(y,i)`$ is violating. $`\square`$

**Lemma 6.4 (count of meeting pairs) [(C9)].** For $`x\in\Omega`$ let $`J(x)`$ be the number of ordered pairs $`(y,y')`$ of distinct elements of $`C_x\cap\Omega`$ that meet. For $`v\in L`$ let $`p_v=|N(v)\cap\Omega|`$, and put $`\Gamma=\sum_{v\in L}p_v^2`$. If $`\Omega\ne\emptyset`$, then $`|\Omega|\ge d_0-\kappa_0>0`$,

```math
\textstyle |\Omega|(d_0-\kappa_0)^2\;\le\;\sum_{x\in\Omega}J(x)\;\le\;(1+t)\Gamma+2\Bigl[t|\Omega|(6t+s_1)+t\sum_{v\in L}p_v|N_L(v)|+K\bar B\Bigr]+2(K+|X|)B ,
```

and $`\Gamma\le 10t^2|\Omega|+\Lambda'`$, $`\ \sum_{v\in L}p_v|N_L(v)|\le 5t^2|\Omega|+\sqrt{\Gamma\Lambda'}`$.

*Proof. Lower bound.* Let $`(x,i)`$ be violating. $`C_x\setminus C_i`$ has more than $`d_0`$ elements (6.2), at least $`d_0-\kappa_0`$ of them ordinary (as $`|C_x\cap D_2|<\kappa_0`$), and these lie in $`\Omega`$ (6.3). For such $`y`$: $`i\notin C_y`$ ($`y\notin M(i)`$, $`y\ne i`$) but $`i\in C_x`$, so $`C_y\ne C_x`$ and $`|C_x\setminus C_y|>d_0`$, with at least $`d_0-\kappa_0`$ ordinary elements, all in $`\Omega`$; each such $`y'`$ ($`y'\ne y`$, $`y'\notin M(y)`$) meets $`y`$. So $`J(x)\ge(d_0-\kappa_0)^2`$ (and $`|\Omega|\ge d_0-\kappa_0>0`$ by (C9)).

*Upper bound.* Each meeting pair has a unique hub $`v`$, and both lie in $`N(v)`$. So $`\sum_{x\in\Omega}J(x)=\sum_v\sum_{x\in\Omega}p_{vx}(p_{vx}-1)`$ with $`p_{vx}=|N(v)\cap C_x\cap\Omega|`$.
- $`v`$ low: $`\sum_x p_{vx}(p_{vx}-1)=\sum N_{yy'}`$ over ordered $`y\ne y'`$ in $`N(v)\cap\Omega`$, where $`N_{yy'}=\#\{x\in\Omega: y,y'\in C_x\}`$. Such $`x`$ differs from $`y,y'`$ ($`y'\notin C_y`$ since $`y'`$ meets $`y`$), so $`x\in M(y)\cap M(y')`$, and by (EI) ($`\delta=1`$) $`N_{yy'}\le 1+t+s(y)+s(y')`$. So $`v`$ contributes at most $`(1+t)p_v(p_v-1)+2(p_v-1)\sum_{y\in N(v)\cap\Omega}s(y)\le(1+t)p_v^2+2p_v\,\mathrm{pos}(v)`$ (for $`p_v\ge 1`$; for $`p_v=0`$ the contribution is $`0`$). The sum of $`p_v\,\mathrm{pos}(v)`$ over $`v\in L`$ is estimated under *Low hubs*.
- $`v\in Z`$: $`p_{vx}\le 1`$ by 6.1, contribution $`0`$.
- $`v`$ full, $`v\notin Z`$: by (T2) for $`v,x`$, $`|N(v)\cap M(x)|=|N(x)\cap M(v)|+1-A_{xv}`$, so $`p_{vx}\le 1+a_{xv}`$ with $`a_{xv}:=|N(x)\cap M(v)|`$, and $`p_{vx}(p_{vx}-1)\le(1+a_{xv})a_{xv}\le 2a_{xv}^2`$. Now $`\sum_x a_{xv}^2\le\sum_{w\in M(v)}d(w)+\sum_{w\ne w'\in M(v)}\mathrm{codeg}(w,w')\le Km(v)+m(v)(m(v)-1)\le(K+|X|)m(v)`$ (as $`M(v)\subseteq X`$). Summing over full $`v`$: $`\le 2(K+|X|)\sum_F m=2(K+|X|)B`$.

*Low hubs* (all sums over $`v\in L`$). $`\sum_v p_v=\sum_{y\in\Omega}|N_L(y)|<5t|\Omega|`$ ($`\Omega`$ avoids $`B_5`$), and $`\sum_v p_v\delta(v)=\sum_{y\in\Omega}S(y)\le|\Omega|(t+s_1)`$ ($`\Omega`$ avoids $`S_{hi}`$). By Lemma 5.2 and Lemma 5.3(e), $`\mathrm{pos}(v)\le(\delta(v)+1)t+t|N_L(v)|+\mathrm{fm}(v)`$; and $`\sum_v p_v\,\mathrm{fm}(v)\le k\bar B`$ by $`p_v\le d(v)\le k`$ and Lemma 5.3(a). Together, as $`k<K`$,

```math
\textstyle\sum_v p_v\,\mathrm{pos}(v)\le t|\Omega|(t+s_1)+5t^2|\Omega|+t\sum_v p_v|N_L(v)|+K\bar B ,
```

which is the square bracket of the statement.

*Bounds on $`\Gamma`$ and $`\sum p_v|N_L(v)|`$.* As $`\Omega\subseteq L`$, $`p_v\le|N_L(v)|`$. So $`\Gamma\le\sum_v p_v|N_L(v)|\le t\sum p_v+\sum p_v(|N_L(v)|-t)^+\le 5t^2|\Omega|+\sqrt{\Gamma\Lambda'}`$ (Cauchy–Schwarz). Since $`\sqrt{\Gamma\Lambda'}\le(\Gamma+\Lambda')/2`$, $`\Gamma\le 10t^2|\Omega|+\Lambda'`$. $`\square`$

**Corollary 6.5 [(C9)].** $`\Omega`$ is empty: if $`x,y`$ are ordinary and $`y\in C_x`$, then $`C_y=C_x`$.
[Otherwise divide 6.4 by $`|\Omega|`$. With $`|\Omega|\ge w_0=d_0-\kappa_0`$, $`\Lambda'\le\bar\Lambda'`$, $`B\le\bar B`$ (Lemma 5.1(e),(b)) and $`|X|\le\bar X`$ (Lemma 5.4): $`\Gamma/|\Omega|\le\Gamma_0`$, $`\sqrt{\Gamma\Lambda'}/|\Omega|\le\sqrt{\Gamma_0\bar\Lambda'/w_0}`$, and the terms with $`\bar B`$ add up to at most $`2(2K+\bar X)\bar B/w_0`$. This contradicts (C9). If $`y\in C_x`$, $`y\ne x`$, then $`y\in M(x)`$, and $`C_y\ne C_x`$ would make $`(y,x)`$ violating.]

---

## 7. The members, and $`\varphi=0`$

**Lemma 7.1 [(C8), (C10)].** (m1) Every member meets $`N(z)`$ in exactly one vertex, for every $`z\in Z`$. (m0) $`|C|\ge Z_0/k`$ for every member $`C`$. (m2) Every member is a clique. (m3) Two distinct members share at most one vertex. (m4) $`\mathrm{mem}(x)\le\delta(x)`$ for $`x\in P_0`$, with equality on ordinary and on full vertices.

*Proof.* (m1) is 6.1. (m0): by (m1), $`\sum_{w\in C}\mathrm{td}(w)=|Z|\ge Z_0`$, and $`\mathrm{td}(w)\le d(w)\le k`$.
(m2) Let $`C=C_i`$. If $`y,y'\in C`$ and $`y`$ is ordinary, then $`C_y=C_i`$ (6.5; trivial for $`y=i`$) contains $`y'\ne y`$, so $`y'\in M(y)`$. If $`x,x'\in C`$ both lie in $`D_2`$ (so both differ from $`i`$ and lie in $`M(i)`$) and met, every ordinary $`y\in C`$ (whose $`C_y=C_i`$ contains $`x,x'`$) would lie in $`M(x)\cap M(x')`$; there are at least $`|C|-\kappa_0\ge Z_0/k-\kappa_0`$ of them, but (EI) bounds $`|M(x)\cap M(x')|`$ by $`D_1^2+t+2s_1`$, because $`x,x'`$ are low and lie in $`P_0`$, so that $`s\le s_1`$ and $`\delta\le D_1`$ at both: this contradicts (C10).
(m3) If two members $`C_i\ne C_j`$ share an ordinary vertex $`y`$, then $`C_i=C_y=C_j`$ (6.5). If they share $`x\ne w`$ in $`D_2`$: $`w\in M(x)`$ ($`C_i`$ is a clique), and $`(C_i\cup C_j)\setminus\{x,w\}\subseteq M(x)\cap M(w)`$ (both are cliques). Now $`|C_i\cup C_j|\ge|C_i|+|C_j\setminus C_i|\ge Z_0/k+d_0`$ (6.2), while (EI′) bounds $`|M(x)\cap M(w)|`$ by $`k-1+t+2s_1+(D_1-1)^2`$: this contradicts (C10).
(m4) Ordinary $`x`$: $`x\in C_x`$, and any member containing $`x`$ equals $`C_x`$ (6.5); so $`\mathrm{mem}(x)=1`$. Full $`x`$: in no member (facts of Section 6). $`x\in P_0\cap D_2`$: $`|Z|>k+1`$ (C8) gives $`z\in Z\setminus N(x)`$, $`z\ne x`$. Each member through $`x`$ is a clique (m2), so its unique vertex in $`N(z)`$ lies in $`M(x)`$; two members through $`x`$ share only $`x`$ (m3), so these vertices are distinct. By (F2), $`|N(z)\cap M(x)|=\delta(x)`$. $`\square`$

So $`\mathrm{def}\ge 0`$ on $`P_0`$. For $`z\in Z`$: $`|\mathcal C|=\sum_{w\in N(z)}\mathrm{mem}(w)`$ by (m1), and $`S(z)=t`$ by (T1), so

```math
\textstyle\varphi=\sum_{w\in N(z)}\mathrm{def}(w)\ge 0\ \text{ for every } z\in Z;\qquad\text{summing over } Z:\ \sum_{x\in P_0}\mathrm{def}(x)\,\mathrm{td}(x)=\varphi|Z|. \qquad \text{(7.1)}
```

**Lemma 7.2 [(C8)].** Let $`x\in P_0`$. (a) For $`z\in Z\setminus N(x)`$ with $`z\ne x`$: $`|N(z)\cap U_x|=\mathrm{def}(x)`$. (b) If $`w\in U_x`$, then $`x\in U_w`$, $`\mathrm{def}(w)\ge 1`$ and $`w\in D_2`$. (c) If $`\mathrm{def}(x)\ge 1`$, then $`x\in D_2`$ and $`|U_x|\ge\mathrm{def}(x)\,\kappa`$.

*Proof.* (a) $`N(z)\cap M(x)`$ has $`\delta(x)`$ elements (F2), all in $`P_0`$; exactly $`\mathrm{mem}(x)`$ of them lie on members through $`x`$ (proof of (m4); for ordinary $`x`$ the same holds, as its member $`C_x`$ meets $`N(z)`$ in one vertex, which lies in $`M(x)`$; for full $`x`$, $`\delta=\mathrm{mem}(x)=0`$). (b) The definition of $`U`$ is symmetric (a member through $`x`$ containing $`w`$ is a member through $`w`$ containing $`x`$). $`x`$ has a test neighbour $`z`$ ($`\mathrm{td}\ge 1`$); $`z`$ is not adjacent to $`w`$ and $`z\ne w`$ ($`w\in M(x)`$); apply (a) at $`w`$: $`x\in N(z)\cap U_w`$, so $`\mathrm{def}(w)\ge 1`$; by (m4) $`w`$ is neither ordinary nor full. (c) Count pairs $`(z,p')`$ with $`z\in Z\setminus(N(x)\cup\{x\})`$ and $`p'\in N(z)\cap U_x`$: at least $`(|Z|-k)\mathrm{def}(x)`$ by (a), at most $`|U_x|(k-1)`$, since $`U_x\subseteq D_2`$ by (b) and vertices of $`D_2`$ have degree $`\le k-1`$. Use $`|Z|\ge Z_0>k`$ (Lemma 5.7, (C8)). $`\square`$

**Lemma 7.3 [(C11)].** $`\varphi=0`$. Consequently $`\mathrm{def}=0`$ and $`U_x=\emptyset`$ for every $`x\in P_0`$.

*Proof.* Let $`D_d=\{x\in P_0:\mathrm{def}(x)\ge 1\}`$ ($`\subseteq D_2`$ by 7.2(c)). By (7.1) and $`\mathrm{td}\le k-1`$ on $`D_2`$: $`\varphi|Z|\le(k-1)\sum_{D_d}\mathrm{def}`$. Fix $`x\in D_d`$. $`M(x)\subseteq L`$ ($`x\notin X`$, $`H`$ empty) and $`U_x\subseteq D_2\cap M(x)`$, so by 7.2(c) and (ID-M), with $`b\ge 0`$, $`s\ge 0`$ on full vertices and $`-\delta(x)^2\le 0`$:

```math
\textstyle\mathrm{def}(x)\,\kappa\le\sum_{M(x)}(\delta-1)\le\delta(x)t+s(x)^-+\sum_{z\in N_L(x)}s(z)^-. \qquad \text{(7.2)}
```

Since $`s(x)^-\le t<\kappa/4`$ ($`S\ge 0`$; (C11)), at least one of the following holds: (class 1) $`\delta(x)t\ge\mathrm{def}(x)\kappa/4`$, or (class 2) $`\sum_{N_L(x)}s^->\mathrm{def}(x)\kappa/2`$.
On class 1: $`\mathrm{def}\le 4t\delta/\kappa\le 8t(\delta-1)/\kappa`$ ($`\delta\ge 2`$), so the sum of $`\mathrm{def}`$ over class 1 is $`\le 8tE/\kappa\le 8tM_2/\kappa`$.
On class 2: let $`R_2`$ be the set of class-2 vertices and $`D_\Sigma=\sum_{x\in R_2}\mathrm{def}(x)\ge|R_2|`$. For $`z\in L`$ with $`s(z)<0`$ let $`R_z=R_2\cap N_L(z)`$ and $`m_z=|R_z|`$ ($`<t`$, Lemma 5.3(b)); sums over $`z`$ run over these $`z`$.

*Claim:* $`m_z\le a_2+\beta_2\,\mathrm{pos}(z)`$. Let $`m_z\ge 1`$. For $`x\ne x'`$ in $`R_z`$ (hub $`z`$), (EI) gives $`|U_x\cap U_{x'}|\le|M(x)\cap M(x')|\le\delta(x)\delta(x')+t+s(x)+s(x')`$. As $`\sum_{R_z}\delta\le S(z)<t`$, the sum of $`|U_x\cap U_{x'}|`$ over ordered pairs is $`\le t^2+m_z^2t+2m_z\,\mathrm{pos}(z)`$. All $`U_x`$ lie in $`D_2`$, $`|D_2|\le M_2`$ and $`|U_x|\ge\kappa`$ (Lemma 7.2(c)), so by Cauchy–Schwarz, as in Lemma 5.5,

```math
\textstyle m_z^2\kappa^2\le M_2\bigl(m_z\kappa+t^2+m_z^2t+2m_z\,\mathrm{pos}(z)\bigr).
```

With $`\kappa^2\ge 2M_2t`$ (C11): $`m_z^2\le\bigl(2M_2/\kappa+4M_2\,\mathrm{pos}(z)/\kappa^2\bigr)m_z+2M_2t^2/\kappa^2`$. Since $`x^2\le px+q`$ with $`p,q\ge 0`$ implies $`x\le p+\sqrt q`$, the claim follows.

*Count.* Put $`Y_2=\sum_z m_z^2`$. Summing the class-2 inequality, with Lemma 5.3(c): $`(\kappa/2)D_\Sigma\le\sum_z s(z)^-m_z\le\sqrt{\bar\Lambda''Y_2}`$. The set $`R_2\subseteq P_0\cap L`$ avoids $`B_5`$ and $`S_{hi}`$, so as in Lemma 5.5 $`\sum m_z\le 5t|R_2|\le 5tD_\Sigma`$, $`\sum m_z\delta(z)\le(t+s_1)D_\Sigma`$, $`\sum m_z\,\mathrm{fm}(z)\le t\bar B`$ and $`\sum m_z\,\mathrm{neg}(z)\le t\sqrt{\bar\Lambda''Y_2}`$. With the claim and Lemma 5.2, $`Y_2\le\mathcal A_2D_\Sigma+\beta_2t\bar B+\mathcal B_2\sqrt{Y_2}`$, so $`Y_2\le\mathcal B_2^2+2\mathcal A_2D_\Sigma+2\beta_2t\bar B`$ and $`(\kappa/2)^2D_\Sigma^2\le\bar\Lambda''(\mathcal B_2^2+2\beta_2t\bar B+2\mathcal A_2D_\Sigma)`$; that is, $`D_\Sigma\le\bar D`$.

Hence $`\varphi|Z|\le(k-1)\bigl(8tM_2/\kappa+\bar D\bigr)<Z_0\le|Z|`$ by (C11) and Lemma 5.7; $`\varphi`$ is an integer $`\ge 0`$, so $`\varphi=0`$. Then (7.1) and $`\mathrm{td}\ge 1`$ give $`\mathrm{def}=0`$ on $`P_0`$, and 7.2(b) gives $`U_x=\emptyset`$. $`\square`$

**Corollary 7.4 (covering).** Every $`x\in P_0`$ lies on exactly $`\delta(x)`$ members, and $`M(x)\cap P_0`$ is contained in their union. [$`\mathrm{mem}=\delta`$ as $`\mathrm{def}=0`$; $`U_x=\emptyset`$.]

---

## 8. Deleting $`E^*`$: a projective plane with a polarity without absolute old points

This section uses (C12).

Let $`G'=G-E^*`$, $`V'=P_0`$, $`t'=t+|E^*|`$, so $`|V'|=k^2+k+1-t'`$. By Lemma 5.6 and (C12), $`1\le t'`$ and $`2t'<k+1`$ (so $`t'\le k`$).
Primes refer to $`G'`$, with the same $`K`$: $`\delta'(x)=K-d'(x)=\delta(x)+|N(x)\cap E^*|\ge 0`$. $`G'`$ has no 4-cycle, so (T1), (T2), (F2) hold in $`G'`$. Let $`M'(x)`$ be the set of vertices of $`V'\setminus\{x\}`$ not meeting $`x`$ in $`G'`$. Then

```math
\textstyle M'(x)=(M(x)\cap P_0)\cup\bigcup_{e\in N(x)\cap E^*}\bigl(N(e)\setminus(\{x\}\cup E^*)\bigr)
```

(a pair that meets in $`G`$ only through a hub $`e\in E^*`$ stops meeting).
- $`Z\subseteq V_0(G')`$: $`z\in Z`$ has no neighbour in $`E^*`$, so $`\delta'(z)=0`$ and $`M'(z)=M(z)=\emptyset`$.
- Every vertex of $`V'`$ is in $`Z`$ or has a neighbour in $`Z`$ ($`\mathrm{td}>d_0>0`$).
- (F1′) A full vertex $`u`$ of $`G'`$ has $`M'(u)=\emptyset`$. [If $`x\in M'(u)`$, $`x`$ has a neighbour $`v\in Z`$ ($`x\notin V_0(G')`$ since $`M'`$ is symmetric); $`v\ne u`$, and $`v`$ is not adjacent to $`u`$ (else $`v`$ is a common neighbour). (T2) in $`G'`$ for $`v,u`$: $`|N'(v)\cap M'(u)|=|N'(u)\cap M'(v)|=0`$, but $`x`$ lies in the left set.]

*Members of $`G'`$.* These are $`t'`$ indexed sets: the $`t`$ members of $`\mathcal C`$ (as $`\varphi=0`$) and $`N(e)\setminus E^*`$ for $`e\in E^*`$. A priori two of them might coincide or one might be empty; (i) below and Lemma 8.1(d) show that neither happens. Each is a clique of $`G'`$ (members of $`\mathcal C`$ are cliques of $`G`$; two vertices of $`N(e)`$ meet in $`G`$ only at $`e`$, which is deleted) and consists of low vertices of $`G'`$ ($`\delta\ge 1`$ in $`G`$, resp. they lost the neighbour $`e`$).
*Covering in $`G'`$.* A low $`x`$ of $`G'`$ lies on exactly $`\delta(x)+|N(x)\cap E^*|=\delta'(x)`$ members (7.4 and the members $`N(e)\setminus E^*`$, $`e\in N(x)`$), and $`M'(x)`$ is covered by them (7.4 for $`M(x)\cap P_0`$; $`N(e)\setminus(\{x\}\cup E^*)`$ lies in the member $`N(e)\setminus E^*`$).

**(i) Two members share at most one point.** Let $`y\ne y'`$ lie on two members. $`y'`$ has a neighbour $`v\in Z`$; $`v`$ is not adjacent to $`y`$ ($`y,y'`$ lie in a common clique), and $`v\ne y`$ because $`y`$, lying on a member, is low in $`G'`$ while $`v`$ is full in $`G'`$. By (F2) in $`G'`$, $`N(v)\cap M'(y)`$ has $`\delta'(y)`$ points; each lies on a member through $`y`$ (covering), and each of the $`\delta'(y)`$ members through $`y`$ has at most one point in $`N(v)`$ (clique). So each point of $`N(v)\cap M'(y)`$ is on exactly one member through $`y`$; but $`y'`$ is in $`N(v)\cap M'(y)`$ and on two. Contradiction.

**(ii) The incidence structure.** Points: $`V'`$. Lines: $`N'(x)`$ for $`x\in V'`$ (indexed by $`x`$), and the $`t'`$ members: $`k^2+k+1`$ lines in all. Two points meeting in $`G'`$ lie on $`N'(\text{hub})`$ only (codegree) and on no member (cliques). Two points not meeting are both low (F1′), lie on a member by covering, and on only one by (i); they lie on no $`N'(x)`$. A point $`x`$ lies on $`d'(x)`$ lines $`N'(y)`$ and on $`\delta'(x)`$ members: on $`k+1`$ lines. Every line misses a point: $`|N'(x)|\le K<|V'|`$, and members contain no point of $`Z\ne\emptyset`$.

**Lemma 8.1 (completion).** Let $`V'`$ be a set of $`k^2+k+1-c'`$ points, $`1\le c'\le k`$, with $`k^2+k+1`$ indexed lines (subsets of $`V'`$), such that two points lie on exactly one line, every point lies on $`k+1`$ lines, and every line misses a point. Then one can add $`c'`$ new points and put each on some lines so that the result is a projective plane of order $`k`$ (every line has $`k+1`$ points, two points lie on exactly one line, two lines meet in exactly one point), every line containing at most $`c'`$ new points.

*Proof.* For a line $`y`$ let $`\partial(y)=k+1-|y|`$ and let $`D(y)`$ be the set of lines disjoint from $`y`$.
(a) $`\partial(y)\ge 0`$: for $`p'`$ off $`y`$, the lines joining $`p'`$ to the points of $`y`$ are distinct.
(b) A point off $`y`$ lies on exactly $`\partial(y)`$ lines of $`D(y)`$. The lines $`\ne y`$ meeting $`y`$ meet it once and number $`k|y|`$, so $`|D(y)|=k\,\partial(y)`$.
(c) The lines through a point partition the other points, so the values $`\partial`$ of the lines through a point add up to $`(k+1)^2-(k+1)-(|V'|-1)=c'`$.
(d) All values $`\partial`$ add up to $`(k+1)(k^2+k+1-|V'|)=c'(k+1)<k^2+k+1`$, so some line has $`\partial=0`$; it meets every line ($`D=\emptyset`$), so no line is empty, and by (c) every $`\partial`$ is $`\le c'`$. A line with $`\partial=0`$ lies in no $`D(y)`$.
For $`\partial(y)=1`$ let $`\Pi(y)=\{y\}\cup D(y)`$: $`k+1`$ pairwise disjoint lines partitioning $`V'`$ (by (b)); if $`y'\in\Pi(y)`$ has $`\partial(y')=1`$, then $`\Pi(y')=\Pi(y)`$ ($`\Pi(y)\setminus\{y'\}\subseteq D(y')`$, both of size $`k`$). Call these sets *pencils*.
(P1) The sum of $`\partial-1`$ over a pencil is $`k(k+1)-|V'|=c'-1`$.
(P2) Two different pencils share at most one line. [Let $`\Pi(y_1)\ne\Pi'`$. Then $`y_1\notin\Pi'`$. The $`k`$ points of $`y_1`$ lie on $`k`$ distinct lines of $`\Pi'`$; so at most one line of $`\Pi'`$ is disjoint from $`y_1`$, and common lines are disjoint from $`y_1`$.]
(P3) If $`\partial(y)=d`$, then the sum of $`\partial-1`$ over $`D(y)`$ is $`k^2d-(|V'|-|y|)d=d(c'-d)`$.
(P4) A line $`y`$ lies in exactly $`\partial(y)`$ pencils. [Let $`d=\partial(y)`$. For $`d=0`$ see (d). For $`d\ge 1`$ let $`\pi`$ be the number of pencils containing $`y`$; their other lines lie in $`D(y)`$ and are distinct by (P2), so $`\pi k\le kd`$. Every line of $`D(y)`$ with $`\partial=1`$ has its pencil containing $`y`$. By (P1) the other lines of the $`\pi`$ pencils carry a $`(\partial-1)`$-sum $`\pi(c'-d)`$; the remaining $`k(d-\pi)`$ lines of $`D(y)`$ have $`\partial\ge 2`$. By (P3), $`d(c'-d)\ge\pi(c'-d)+k(d-\pi)`$, so $`(d-\pi)(c'-d-k)\ge 0`$ with $`c'-d-k<0`$: $`\pi=d`$.]
Each pencil has exactly one line through a given point $`p'`$, so the number of pencils is the sum of $`\partial`$ over the lines through $`p'`$, which is $`c'`$ by (P4) and (c). Two pencils share exactly one line [$`k`$ lines of $`\Pi'`$ meet $`y_1`$, the remaining one lies in $`D(y_1)`$; then use (P2)]. Add one new point to each pencil, on all its lines. Every line now has $`k+1`$ points (P4). Two old points lie on one line; an old point and a new point lie on the unique line of the pencil through the old point; two new points lie on the unique common line of their pencils. So any two of the $`k^2+k+1`$ points lie on exactly one line, all lines have $`k+1`$ points, and every point is on $`k+1`$ lines. Two distinct lines $`\ell,\ell'`$ meet exactly once: at most once (two common points would force $`\ell=\ell'`$ as point sets, impossible as two points lie on one line and $`|\ell|\ge 2`$); and taking $`p'\in\ell'\setminus\ell`$, the $`k+1`$ lines through $`p'`$ meet $`\ell`$ in its $`k+1`$ points, each once, so $`\ell'`$ meets $`\ell`$. A line $`y`$ contains $`\partial(y)\le c'`$ new points. $`\square`$

**(iii) Polarity.** Apply Lemma 8.1 with $`c'=t'`$. Order the points as $`V'`$ followed by the new points, and the lines as $`N'(x)`$, $`x\in V'`$ (same order), followed by the members. The incidence matrix (lines $`\times`$ points) is

```math
\mathcal I=\begin{pmatrix} A' & B' \\ C' & D' \end{pmatrix},
```

where $`A'`$ is the adjacency matrix of $`G'`$ (symmetric, zero diagonal), and $`\mathcal I\mathcal I^{\mathsf T}=\mathcal I^{\mathsf T}\mathcal I=kI+J`$ (a plane of order $`k`$). Upper-left blocks: $`A'^2+B'B'^{\mathsf T}=A'^2+C'^{\mathsf T}C'`$, so $`B'B'^{\mathsf T}=C'^{\mathsf T}C'`$. Read as: for $`x,y\in V'`$, the number of new points $`o`$ with $`x,y\in O_o:=\{x: o\in N'(x)\}`$ equals the number of members containing $`x`$ and $`y`$; off the diagonal this is $`\le 1`$ (Lemma 8.1, (i)).
$`|O_o|\ge k+1-c'>c'`$ ($`o`$ lies on $`k+1`$ lines, at most $`c'`$ of them members), and every member has at least $`k+1-c'>c'`$ points ($`\partial\le c'`$).
If some $`O=O_o`$ lay in no member, restrict the $`c'`$ member rows to $`O`$, giving a matrix $`R`$ ($`c'\times|O|`$). Each pair of points of $`O`$ lies in exactly one member, and each point $`p'\in O`$ in $`r_{p'}\ge 2`$ members (if only one, that member would contain $`O`$). Then $`R^{\mathsf T}R=J+\mathrm{diag}(r_{p'}-1)`$ is positive definite, so $`|O|\le c'`$: contradiction. Symmetrically every member lies in some $`O_o`$. So $`O_o`$ lies in a member which lies in some $`O_{o'}`$; as $`|O_o|\ge 2`$ and two points lie in at most one $`O_{o''}`$, $`o=o'`$ and $`O_o`$ is a member. The map from $`o`$ to that member is injective (same reason), hence a bijection; renumbering the new points, $`C'=B'^{\mathsf T}`$. Upper-right blocks: $`A'C'^{\mathsf T}+B'D'^{\mathsf T}=J=A'^{\mathsf T}B'+C'^{\mathsf T}D'`$, i.e. $`A'B'+B'D'^{\mathsf T}=A'B'+B'D'`$, so $`B'(D'-D'^{\mathsf T})=0`$. $`B'^{\mathsf T}B'`$ has diagonal entries $`|O_o|>c'`$ and off-diagonal entries $`\le 1`$, so it is strictly diagonally dominant, hence nonsingular, and $`D'=D'^{\mathsf T}`$. Thus $`\mathcal I`$ is symmetric, and point $`i\mapsto`$ line $`i`$ is a polarity of the plane. Its absolute points are the $`i`$ with $`\mathcal I_{ii}=1`$; for old points $`\mathcal I_{xx}=A'_{xx}=0`$. So it has at most $`c'=t'<k+1`$ absolute points, contradicting Baer's theorem. This contradiction refutes (A) and proves Theorem B. $`\square`$

---

## 9. Proof of (C1)–(C12) for every row

**9.1 The constants.**

| $`c`$ | $`k_0`$ | $`\alpha`$ | $`\beta`$ | $`\gamma`$ | $`\epsilon`$ | $`\theta`$ | $`\zeta`$ |
|---|---|---|---|---|---|---|---|
| $`1/100`$ | $`10^{4}`$ | $`0.277`$ | $`36`$ | $`0.234`$ | $`0.169`$ | $`0.63`$ | $`0.614`$ |
| $`347/5000`$ | $`6.7\cdot 10^{6}`$ | $`0.1582`$ | $`22.699`$ | $`0.0593`$ | $`0.1556`$ | $`0.4727`$ | $`0.7093`$ |
| $`1/11`$ | $`10^{10}`$ | $`0.19`$ | $`30`$ | $`0.049`$ | $`0.17`$ | $`0.495`$ | $`0.692`$ |
| $`1/10`$ | $`10^{11}`$ | $`0.202`$ | $`32`$ | $`0.105`$ | $`0.175`$ | $`0.502`$ | $`0.694`$ |
| $`3/20`$ | $`10^{16}`$ | $`0.245`$ | $`36`$ | $`0.086`$ | $`0.255`$ | $`0.503`$ | $`0.651`$ |
| $`1/5`$ | $`10^{40}`$ | $`0.329`$ | $`47`$ | $`0.084`$ | $`0.308`$ | $`0.666`$ | $`0.585`$ |

Recall $`D_1=\gamma\sqrt k`$, $`s_1=\beta(t+t^{3/2})`$, $`\kappa_0=\alpha k`$, $`\bar E_1=\epsilon k`$, $`d_0=\theta k`$, $`Z_0=\zeta k^2`$, $`A^*=k^2/4`$, $`g=\sqrt{2\Psi'}`$.

**9.2 Seven small quantities.** Put $`\tau=t/k^{3/5}\in(0,c]`$ and $`e_k=k^{-1/10}`$, and

```math
q_1=\tfrac1k=e_k^{10},\quad q_2=\tfrac{1}{\sqrt k}=e_k^{5},\quad q_3=\tfrac tk=\tau e_k^{4},\quad q_4=\tfrac{t^{3/2}}{k}=\tau^{3/2}e_k,
```
```math
q_5=\tfrac{t^3}{k^2}=\tau^3e_k^{2},\quad q_6=\tfrac{t^2}{k^{3/2}}=\tau^2e_k^{3},\quad q_7=\tfrac{t^{5}}{k^3}=\tau^{5}.
```

Each $`q_i`$ is a monomial $`\tau^{a}e_k^{b}`$ with $`a,b\ge 0`$, hence nondecreasing in $`\tau`$ and in $`1/k`$. The only other facts used are $`t\ge 1`$ (so $`t\le t^{3/2}\le t^2`$ and $`t^{-1/2}\le 1`$), $`t\le k`$, and $`k+1-4t>0`$ (the first margin of (C1)).

**9.3 Upper bounds.** Define, from the $`q_i`$ and the constants,

```math
\bar d_1=1-4q_3-\tfrac{1+q_1}{2},\qquad \bar d_2=1-4q_3-2q_3(1+q_1)(1+q_3),
```
```math
\bar m_1=\frac{(1+q_1+q_1^2)(1+3q_1)}{\bar d_1},\qquad \bar m=\frac{(1+q_1+q_1^2)(1+3q_1)}{\bar d_2},\qquad \bar\mu=(1+q_3)q_1+q_3(1+2q_1)\bar m,
```
```math
\bar n=\sqrt{(1+q_1)(1+3q_1)}+(1+q_1)(1+q_3)q_4+(1+q_1)(1+2q_1)q_4\bar m,\qquad \bar b=q_4+1+q_1+\bar n,\qquad \bar b'=\max(1+q_1,\ \bar n+q_4),
```
```math
\bar\psi=1+q_1+\bar b,\qquad \ell_a=\sqrt{1+3q_1}+\sqrt{1+q_1}\,\bigl(q_4(1+q_3)+q_4(1+2q_1)\bar m\bigr),\qquad \bar\ell=\ell_a^2,\qquad \bar x=\frac{2q_4\bar\psi}{1-\gamma q_2}+q_1+\frac{q_6\bar m}{\gamma-q_2},
```
```math
\bar g=\sqrt{2(\epsilon q_1+q_4\bar b)},\qquad \bar\kappa=\zeta-q_1,\qquad \bar v=\bigl(\ell_a\sqrt{q_7}+\sqrt{1+q_1}\,q_6\bigr)^2,\qquad \bar s=6q_3+\beta(q_3+q_4),
```
```math
\bar r=\frac{2\bar v}{(\alpha-2q_3)^2}\Bigl[\frac{10\bar m}{\alpha}+\frac{4\bar m\bar s}{\alpha^2}\Bigr]+\frac{1}{\alpha-2q_3}\sqrt{\Bigl(\frac{4\bar m\bar v}{\alpha^2}\Bigr)^2+\frac{8\bar m\bar b\,q_4\bar v}{\alpha^2}},
```
```math
\bar h=\frac{8\bar v}{\bar\kappa^2}\Bigl[\frac{5(2\bar m+\sqrt{2\bar m})}{\bar\kappa}+\frac{4\bar m\bar s}{\bar\kappa^2}\Bigr]+\frac{2}{\bar\kappa}\sqrt{\Bigl(\frac{4\bar m\bar v}{\bar\kappa^2}\Bigr)^2+\frac{8\bar m\bar b\,q_4\bar v}{\bar\kappa^2}} .
```

Each of these is built from the $`q_i`$ by sums and products with nonnegative coefficients, square roots, maxima, and division by $`\bar d_1,\bar d_2,1-\gamma q_2,\gamma-q_2,\alpha-2q_3,\bar\kappa`$ and constants (in 9.4 also by $`1-\bar\mu/4`$), which are nonincreasing in the $`q_i`$ (and positive, by the margins below); hence $`\bar d_1,\bar d_2,\bar\kappa`$ are nonincreasing and all the others are nondecreasing in $`\tau`$ and $`1/k`$. They bound the quantities of 1.4 as follows (each line uses $`n\in[k^2,k^2(1+q_1+q_1^2)]`$, $`K=k(1+q_1)`$, $`T=tk(1+q_1)`$, $`tk\le A_0=tk(1+q_3)`$, $`\Lambda\le t^2k(1+3q_1)`$, $`G_0\ge k^2(k-4t)`$ and the earlier lines):

- $`d_1\ge k^3\bar d_1`$, $`d_2\ge k^3\bar d_2`$; $`M_1\le\bar m_1t^2`$, $`M_2\le\bar m\,t^2`$.
- $`\mu_1\le(tk(1+q_3)+k(1+2q_1)\bar m t^2)/k^2=\bar\mu\,t`$.
- $`N_1\le t^{3/2}k\sqrt{(1+q_1)(1+3q_1)}+t^2k(1+q_1)\bar\mu\le\bar n\,t^{3/2}k`$, using $`t^{1/2}q_1\le q_4`$ and $`t^{1/2}q_3=q_4`$.
- $`\bar B\le\bar b\,t^{3/2}k`$ (as $`t^2\le q_4t^{3/2}k`$, $`T\le(1+q_1)t^{3/2}k`$); also $`\bar B\le(1+q_1)tk+(\bar n+q_4)t^{3/2}k\le\bar b'(t+t^{3/2})k`$, so $`\bar B/s_1\le\bar b'k/\beta`$.
- $`\Psi\le\bar\psi\,t^{3/2}k`$; $`\bar\Lambda'\le\bar\ell\,t^2k`$; $`\bar X\le\bar x\,k`$ (with $`K-D_1\ge k(1-\gamma q_2)`$ and $`M_2/(D_1-1)\le q_6\bar m k/(\gamma-q_2)`$).
- $`g\le\bar g k`$ (as $`\Psi'\le\epsilon k+\bar b t^{3/2}k`$); $`\kappa\ge(Z_0-k)/k=\bar\kappa k`$; $`6t+s_1=\bar s k`$.
- $`\bar\Lambda''\,t^3/k^4\le\bar v`$. Indeed $`\sqrt{\bar\Lambda''}\le t\sqrt{k(1+3q_1)}+(1+\bar\mu t)\sqrt{tk(1+q_1)}`$; multiplied by $`t^{3/2}/k^2`$ the three terms are $`\sqrt{q_7}\sqrt{1+3q_1}`$, $`q_6\sqrt{1+q_1}`$ and $`\sqrt{q_7}\sqrt{1+q_1}\;t^{1/2}\bar\mu`$, and $`t^{1/2}\bar\mu\le q_4(1+q_3)+q_4(1+2q_1)\bar m`$.
- $`\bar R\le\bar r k`$. With $`\sqrt{x^2+y}\le x+\sqrt y`$, $`\bar R\le 2\bar\Lambda''\mathcal A_1/(\kappa_0-2t)^2+\sqrt{(\bar\Lambda''\beta_1t)^2+2\beta_1t\bar B\bar\Lambda''}\,/(\kappa_0-2t)`$; here $`\kappa_0-2t=(\alpha-2q_3)k`$, $`a_1\le 2\bar mt^2/(\alpha k)`$, $`\beta_1\le 4\bar mt^2/(\alpha^2k^2)`$, so $`\mathcal A_1\le\frac{t^3}{k}\bigl[\frac{10\bar m}{\alpha}+\frac{4\bar m\bar s}{\alpha^2}\bigr]`$, $`\bar\Lambda''\beta_1t\le 4\bar m\bar vk^2/\alpha^2`$ and $`2\beta_1t\bar B\bar\Lambda''\le 8\bar m\bar bq_4\bar vk^4/\alpha^2`$.
- $`\bar D\le\bar h k`$: the same with $`\kappa/2\ge\bar\kappa k/2`$ for $`\kappa_0-2t`$, $`\beta_2\le 4\bar mt^2/(\bar\kappa^2k^2)`$ and $`a_2\le t^2(2\bar m+\sqrt{2\bar m})/(\bar\kappa k)`$.

**9.4 The margins.** Each condition follows from the positivity (for the non-strict ones, nonnegativity) of the stated margin, by the bounds of 9.3:

- (C1): $`1-4q_3`$; $`\tfrac14-q_3(1+q_3)`$; $`\bar d_1`$.
- (C2): $`\tfrac14-\bar\eta-q_1-q_1^2`$, where $`\bar\eta=8q_3(1+q_1)+16q_3^2(1+q_1)^2+4q_3\bar\xi`$ and $`\bar\xi=2+4q_3+4q_1+8q_3q_1`$. [$`\xi=t+1+4t^2/k+4t/k+8t^2/k^2\le\bar\xi t`$, $`\rho=1+4q_3(1+q_1)`$, $`\eta-1\le\bar\eta`$, and $`n-k^2/\eta\le k^2(\eta-1)+k+1`$.]
- (C3): $`1-q_3\bar m_1`$; $`\bar d_2`$.
- (C4): $`1-q_1-2q_1^2-q_3^2\bar m-\bar w`$, where, with $`\bar l=q_3(1+q_1+q_3\bar m)\ge l^*/k^2`$,

```math
\bar w=2\bar l+q_3^2\bar m+q_3^2+q_4\sqrt{(1+q_1+q_3\bar m)(1+3q_1)}+(1+q_1+q_3\bar m)\bigl(q_3^2(1+q_3)+q_5(1+2q_1)\bar m\bigr)\ \ge W_1/k^2 .
```

- (C5): $`\gamma-2q_2`$; $`1-\gamma q_2`$; $`(1-\gamma q_2)^2-2q_4\bar\psi`$; $`4-\bar\mu`$.
- (C6): $`\alpha-2q_3`$; $`\alpha^2-2\bar m(q_3^2+q_5)`$; and

```math
\epsilon-\Bigl[\bar x+\frac{1+3q_1}{16(1-\bar\mu/4)^2}+\frac{\bar b'}{\beta}+\frac{q_6\bar m}{\gamma-q_2}+\bar r\Bigr]
```

  (the five terms bound $`\bar X/k`$, $`\Lambda/((4t-\mu_1)^2k)`$, $`\bar B/(s_1k)`$, $`M_2/((D_1-1)k)`$ and $`\bar R/k`$).
- (C7): $`1-q_1-\gamma q_2-5q_3-3\bar g-\epsilon-\theta`$.
- (C8): $`1-q_4\bar\psi-(1+2q_1)(\epsilon+\bar g+q_1)-\zeta`$; $`\zeta-q_1-2q_1^2`$.
- (C9): $`\theta-2\alpha`$; and, with $`\omega_0=\theta-\alpha`$,

```math
\omega_0^2-\Bigl[\Bigl(10+\frac{\bar\ell}{\omega_0}\Bigr)(q_3^2+q_5)+12q_3^2+2\beta(q_3^2+q_3q_4)+10q_5+2q_5\sqrt{\Bigl(10+\frac{\bar\ell}{\omega_0}\Bigr)\frac{\bar\ell}{\omega_0}}+\frac{2(2+2q_1+\bar x)\,\bar b\,q_4}{\omega_0}\Bigr]
```

  (the condition divided by $`k^2`$, using $`\Gamma_0\le(10+\bar\ell/\omega_0)t^2`$).
- (C10): $`\zeta-\alpha-\gamma^2-q_3-2\beta(q_3+q_4)`$; $`\zeta+\theta-1-q_1-q_3-2\beta(q_3+q_4)-\gamma^2`$ (using $`(D_1-1)^2\le D_1^2`$).
- (C11): $`\bar\kappa-4q_3`$; $`\bar\kappa^2-2\bar mq_5`$; $`\zeta-8\bar mq_5/\bar\kappa-\bar h`$ (the last after division by $`k^2`$, with $`k-1\le k`$).
- (C12): $`1-2(q_3+\epsilon+\bar g+q_1)`$.

**9.5 Monotonicity and the corner.** Every margin is a constant minus a nondecreasing function of $`(q_1,\dots,q_7)`$ (or a square of a nonincreasing positive factor, such as $`\bar\kappa^2`$ or $`(1-\gamma q_2)^2`$, minus such a function), so it is nonincreasing in $`\tau`$ and in $`1/k`$. Over the region $`k\ge k_0`$, $`0<\tau\le c`$ its infimum is therefore its value at the corner $`\tau=c`$, $`k=k_0`$, i.e. at

```math
q_1=k_0^{-1},\ q_2=k_0^{-1/2},\ q_3=c\,k_0^{-2/5},\ q_4=c^{3/2}k_0^{-1/10},\ q_5=c^3k_0^{-1/5},\ q_6=c^2k_0^{-3/10},\ q_7=c^{5}.
```

(The positivity of the denominators along the region also follows from monotonicity and their positivity at the corner.) The program `code/quadrilaterals_every_k.py` evaluates all margins at the corner of each row in exact rational interval arithmetic (the root $`k_0^{1/10}`$ and the square roots enclosed by rational bounds) and prints `PASS`; every margin is positive, the smallest being at least $`7.5\cdot10^{-2}`$, $`7.6\cdot10^{-5}`$, $`1.9\cdot10^{-2}`$, $`2.0\cdot10^{-2}`$, $`1.2\cdot10^{-2}`$, $`7.9\cdot10^{-3}`$ in the six rows, in the order of the table. (In the row $`c=347/5000`$ five margins lie between $`7.6\cdot10^{-5}`$ and $`2.7\cdot10^{-4}`$; the enclosing intervals are far narrower than that.) The same program rejects thirty-seven rows with a wrong entry: five for each of the six rows ($`\epsilon=1/16`$; $`c=2/5`$; $`\beta=1`$; $`\alpha=1/50`$ with $`c\ge 1/10`$; $`k_0`$ too small) and seven close to the row $`c=347/5000`$ ($`\epsilon`$ lowered by $`3\cdot10^{-4}`$; $`\theta`$ or $`\zeta`$ raised or lowered by $`3\cdot10^{-4}`$; $`c=350/5000`$; $`k_0=6\cdot10^6`$). As a further check, not part of the proof, it evaluates the conditions (C1)–(C12) of Section 2 themselves, in interval arithmetic, at sample points, and it verifies the numbers $`k_1`$ of the table. In the program the conditions carry the names (C1)–(C12), the constants are `alpha, beta, gamma, eps, theta, zeta`, and the small quantities are `q1, ..., q7`. Hence (C1)–(C12) hold for every row, every $`k\ge k_0`$ and every $`1\le t\le c k^{3/5}`$, which completes the proof of Theorem B and of Theorem A. $`\square`$

---

*References.*
[EV] An upper bound for the multicolour Ramsey number $`R_k(C_4)`$, $`k`$ even, 2026, https://github.com/nik190799/math-proofs/blob/main/erdos-555/proof-quadrilaterals-even-two-thirds.md.
R. Baer, Polarities in finite projective planes, Bull. Amer. Math. Soc. 52 (1946), 77–93.
F. R. K. Chung and R. L. Graham, On multicolor Ramsey numbers for complete bipartite graphs, J. Combin. Theory Ser. B 18 (1975), 164–169.
J. Davies, Completing rectangle-free arrays to projective planes, preprint, 18 December 2026, https://hexagonmath.org/pdf/2612.04037.
