# An upper bound for the multicolour Ramsey number $`R_k(C_4)`$, $`k`$ even

$`R_k(C_4)`$ is the least $`N`$ such that every colouring of the edges of $`K_N`$ with $`k`$ colours contains a monochromatic $`4`$-cycle. The classical bound is $`R_k(C_4)\le k^2+k+1`$. We improve it by order $`k^{2/3}`$ when $`k`$ is even.

Earlier upper bounds by others known to us: $`k^2+k+1`$ for every $`k\ge2`$ (Chung 1974, Irving 1974); $`k^2+k-1`$ for even $`k\ge6`$ (T. Li, Q. Lin, Acta Math. Appl. Sin. Engl. Ser. 41 (2025), 286–294); and $`k^2+k+1-\lfloor\sqrt k/3\rfloor`$ for $`k\ge9`$, which follows from Theorem 5 of J. Davies, [Completing rectangle-free arrays to projective planes](https://hexagonmath.org/pdf/2612.04037) (preprint, 18 December 2026), together with Baer's theorem. That last bound is at least as strong as the row $`c=1/8`$ below for even $`k`$ from $`36`$ to $`402`$; from $`k=404`$ on the bound here is stronger.

The proof is by hand, except that a list of explicit inequalities for even $`k\le10^6`$ is checked by a short exact program. It has not been peer reviewed, and no human expert has read it yet. It is not formalised in Lean.

**Theorem.** Let $`k`$ be even and $`c`$, $`k`$ as in the table. Then

```math
R_k(C_4)\le k^2+k+1-\left\lfloor c\,k^{2/3}\right\rfloor .
```

| $`c`$ | range of even $`k`$ |
|---|---|
| $`1/8`$ | all $`k\ge 2`$ (non-trivial from $`k=24`$) |
| $`1/2`$ | $`k\ge 404`$ |
| $`7/10`$ | $`k\ge 1068`$ |
| $`4/5`$ | $`k\ge 5362`$ |
| $`9/10`$ | $`k\ge 10^8`$ |

When the floor is $`0`$ this is the classical bound, which is reproved in Section 6.

## 0. Reduction to one graph

Throughout, $`k`$ is even, $`t\ge 1`$ is an integer and

```math
K=k+1,\qquad n=k^2+k+1-t,\qquad T=tK .
```

For a graph $`G`$ on $`n`$ vertices put $`\delta(v)=K-d(v)`$ and $`\sigma(G)=\sum_v\delta(v)`$.

**Theorem 1.** Let $`k`$ be even, $`t\ge1`$, and suppose that conditions (E1)–(E4) of Section 4 hold for some real $`A^*>0`$. Then every graph on $`n`$ vertices without a $`4`$-cycle satisfies $`\sigma(G)>t(k+1)`$.

*Theorem 1 implies $`R_k(C_4)\le n`$.* Colour the edges of $`K_n`$ with $`k`$ colours and let $`G_i`$ be the spanning graph (all $`n`$ vertices) of colour $`i`$, with degrees $`d_i`$. At each vertex $`v`$,

```math
\sum_{i=1}^k\bigl(K-d_i(v)\bigr)=k(k+1)-(n-1)=t .
```

Hence $`\sum_i\sigma(G_i)=tn`$, and some colour has

```math
\sigma(G_i)\le \frac{tn}{k}=t(k+1)-\frac{t(t-1)}{k}\le t(k+1).
```

By Theorem 1 this colour contains a $`4`$-cycle. $`\square`$

From now on $`G`$ has no $`4`$-cycle and $`\sigma(G)=T-b`$ with $`b\ge 0`$; we derive a contradiction.

## 1. Notation and identities

Since $`G`$ has no $`4`$-cycle, two vertices have at most one common neighbour.

- $`L,F,H`$: the vertices with $`\delta>0`$, $`\delta=0`$ (*full* vertices, degree $`k+1`$), $`\delta<0`$ (*high* vertices).
- $`N_L(v)=N(v)\cap L`$ and $`S(v)=\sum_{w\in N(v)}\delta(w)`$.
- $`\Phi(v)`$: the vertices $`w\ne v`$ having no common neighbour with $`v`$; $`m(v)=|\Phi(v)|`$. This relation is symmetric.
- $`l=|L|`$, $`P=\sum_L\delta`$, $`E=\sum_L(\delta-1)=P-l\ge 0`$, $`Y=\sum_L(\delta-1)(\delta-2)\ge0`$, $`X_2=\sum_L\delta^2=P+2E+Y`$.
- For $`h\in H`$: $`j(h)=-\delta(h)\ge1`$ and $`f(h)`$ = number of neighbours of $`h`$ outside $`L`$. $`Q=\sum_H j`$, $`r=|H|\le Q`$. Then $`\sigma=P-Q`$, so $`P=T-b+Q`$.
- For $`u\in L`$: $`a(u)=|N_L(u)|-t+1`$ and $`e(u)=\sum_{w\in N_L(u)}(\delta(w)-1)\ge 0`$; $`\varepsilon=\sum_L e\ge0`$. $`S_{LL}=\sum_{u\in L}\sum_{w\in N_L(u)}\delta(w)=\sum_L|N_L(u)|+\varepsilon`$.
- $`B=\sum_{v\in F\cup H}m(v)`$ and $`B''=\sum_{v\in F\cup H}|\Phi(v)\cap L|\le B`$.
- $`A_0=t(k+t)`$, $`\Lambda=t^2(k-t+3)-t`$, $`S_0=E+b+Q`$, $`Z=E+Q`$, $`\nu=E+b-Q`$.

Note $`K^2-n=k+t`$ and $`|\nu|\le S_0`$, and

```math
l=P-E=T-\nu. \qquad \text{(0)}
```

**(T1)** For every vertex $`v`$:

```math
m(v)=k\,\delta(v)+S(v)-t. \qquad \text{(T1)}
```

*Proof.* The vertices $`w\ne v`$ with a common neighbour with $`v`$ are counted exactly once in $`\sum_{x\in N(v)}(d(x)-1)=k\,d(v)-S(v)`$, so $`m(v)=n-1-k\,d(v)+S(v)`$; substitute $`d(v)=K-\delta(v)`$.

**(S1)** Since $`\sum_v S(v)=\sum_v\delta(v)d(v)=K\sigma-\sum_v\delta^2`$,

```math
\sum_V m=(2k+1)\sigma-\sum_V\delta^2-tn. \qquad \text{(S1)}
```

The left side is $`\ge0`$, so $`\sigma>0`$; hence $`P>Q`$ and $`l>0`$.

**(T3)**

```math
B+S_{LL}+X_2+\sum_H jf=t(k+t)-Kb+Q+tl. \qquad \text{(T3)}
```

*Proof.* By (T1), $`\sum_L m=kP+S_{LL}-\sum_H j\,|N_L(h)|-tl`$, because the neighbours of $`u\in L`$ in $`H`$ contribute negatively to $`S(u)`$. Subtract this from (S1), and use $`|N_L(h)|=K+j(h)-f(h)`$ for $`h\in H`$.

**(B1)** Substituting $`S_{LL}=tl-\sum_L(1-a)+\varepsilon`$ and $`X_2=P+2E+Y`$ into (T3):

```math
B=t^2-t-kb+\sum_L(1-a)-\varepsilon-2E-Y-\sum_H jf. \qquad \text{(B1)}
```

**(L1)**

```math
X_2+tr\le K\sigma+Q. \qquad \text{(L1)}
```

*Proof.* For $`h\in H`$, $`m(h)\ge0`$ and (T1) give $`S(h)\ge kj(h)+t`$; since neighbours outside $`L`$ have $`\delta\le0`$, also $`\sum_{w\in N_L(h)}\delta(w)\ge S(h)`$. Summing over $`H`$, and using that a vertex $`u\in L`$ has at most $`d(u)`$ neighbours in $`H`$: $`kQ+tr\le\sum_L\delta(u)d(u)=KP-X_2`$. Now use $`P=\sigma+Q`$.

**(PAIR)** Define a value on every vertex: $`\mathrm{val}(h)=|N_L(h)|-t-j(h)`$ on $`H`$, $`\mathrm{val}(v)=|N_L(v)|-t`$ on $`F`$, $`\mathrm{val}(u)=a(u)`$ on $`L`$. Then

```math
\sum_V\mathrm{val}^2+2\varepsilon+Y+(B-B'')+(k+3)E+(k+2t)b+(k+1-4t)Q=\nu^2+\Lambda, \qquad \text{(PAIR)}
```

```math
c_1:=\sum_V\mathrm{val}=A_0-K\nu-Z .
```

*Proof.* Count ordered pairs of distinct vertices of $`L`$: such a pair has either no common neighbour or exactly one, so

```math
l^2-l=\sum_{u\in L}|\Phi(u)\cap L|+\sum_V\bigl(|N_L(v)|^2-|N_L(v)|\bigr),
```

and $`\sum_{u\in L}|\Phi(u)\cap L|=\sum_L m-B''`$. Write $`|N_L|^2-|N_L|`$ as $`\mathrm{val}^2+(2t-1)|N_L|-t^2`$ on $`F`$, as $`\mathrm{val}^2+(2t-3)|N_L|-(t-1)^2`$ on $`L`$, and as $`\mathrm{val}^2+(2t-1)|N_L|-t^2+2j|N_L|-2tj-j^2`$ on $`H`$. Use $`\sum_V|N_L|=Kl-P`$, $`\sum_L|N_L|=S_{LL}-\varepsilon`$, then (T3) for $`S_{LL}`$ (the terms $`jf`$ cancel), $`P=T-b+Q`$ and $`l=T-\nu`$. The formula for $`c_1`$ follows in the same way from the sums of $`|N_L|`$.

## 2. Few low vertices

**Step A.** $`l-T\le A^*`$.

If $`Q<A^*`$ then $`l-T=-\nu\le Q<A^*`$. Let $`Q\ge A^*`$ and put

```math
p=1+\frac{T}{A^*},\qquad x=t+1+\frac{t(t+1)k+2t^2}{A^*},\qquad \zeta=p^2+\frac{kx}{A^*}.
```

Then $`P\le T+Q\le pQ`$. By (T3), dropping the non-negative terms on the left, and with $`l\le P\le T+Q`$:

```math
X_2\le t(k+t)+Q+t(T+Q)=(t+1)Q+t(t+1)k+2t^2\le xQ .
```

For $`h\in H`$ we have $`kj(h)\le\sum_{w\in N_L(h)}\delta(w)`$. Square and sum over $`H`$. Two different vertices of $`L`$ have at most one common neighbour in $`H`$, and a vertex of $`L`$ has degree at most $`k`$, so

```math
k^2\sum_H j^2\le P^2+kX_2\le \zeta Q^2 .
```

By Cauchy–Schwarz $`Q^2\le r\sum_H j^2`$, so $`r\ge k^2/\zeta`$, and since $`L`$ and $`H`$ are disjoint, $`l\le n-k^2/\zeta\le A^*+T`$ by (E1).

**Step B.** $`c_1^2-n\nu^2\ge-2KS_0\max(A_0,\,l-T)`$.

Indeed

```math
c_1^2-n\nu^2=(k+t)\nu^2-2K\nu(A_0-Z)+(A_0-Z)^2 ,
```

and the middle term is negative only in two cases. If $`\nu>0`$ and $`Z<A_0`$, then $`\nu\le S_0`$ and $`0<A_0-Z\le A_0`$. If $`\nu<0`$ and $`Z>A_0`$, then $`|\nu|=l-T`$ by (0) and $`0<Z-A_0\le S_0`$.

In (PAIR) drop $`Y\ge0`$ and $`B-B''\ge0`$, and use that the coefficients of $`E,b,Q`$ are all at least $`k+1-4t`$ (as $`t\ge1`$). With $`\mu=c_1/n`$ we have $`\sum_V(\mathrm{val}-\mu)^2=\sum_V\mathrm{val}^2-c_1^2/n`$, and Step B gives

```math
\sum_V(\mathrm{val}-\mu)^2+2\varepsilon+S_0\Bigl[(k+1-4t)-\frac{2K\max(A_0,\,l-T)}{n}\Bigr]\le\Lambda. \qquad \text{(1)}
```

By Step A the bracket is at least $`d_1/n>0`$ (condition (E2)), so $`S_0\le M_1:=n\Lambda/d_1`$. Hence $`l-T=-\nu\le Q\le S_0\le M_1`$, and the bracket is at least $`\kappa:=d_2/n>0`$ (condition (E3)). Therefore

```math
\sum_V(\mathrm{val}-\mu)^2\le\Lambda-\kappa S_0,\qquad S_0\le M:=\Lambda/\kappa . \qquad \text{(2)}
```

Note that (E2) forces $`4t<k+1`$, so $`\Lambda=t\bigl(t(k-t+3)-1\bigr)>0`$ and $`M>0`$. High vertices are allowed throughout; it is not claimed that $`H`$ is empty.

## 3. Parity and the contradiction

Let $`v`$ be a full vertex. Its degree $`k+1`$ is odd, and $`N(v)`$ induces a graph of maximum degree at most $`1`$ (a vertex of $`N(v)`$ with two neighbours in $`N(v)`$ would close a $`4`$-cycle through $`v`$). So some neighbour of $`v`$ has no neighbour in $`N(v)`$, that is, no common neighbour with $`v`$; thus $`m(v)\ge1`$. As $`m\ge 0`$ on $`H`$, $`B\ge|F|=n-l-r`$. In (B1) the terms $`-kb,\ -\varepsilon,\ -2E,\ -Y,\ -\sum_H jf`$ are $`\le0`$; dropping them,

```math
n-l-r\le t^2-t+l-\sum_L a .
```

Write $`s=S_0`$. On $`L`$ the values are $`a`$, so by Cauchy–Schwarz and (2),

```math
-\sum_L a=\sum_L(\mu-a)-l\mu\le\sqrt{l(\Lambda-\kappa s)}-l\mu .
```

Also $`-n\mu=K\nu+Z-A_0=(K+1)E+Kb-kQ-A_0\le(K+1)s`$, so $`-l\mu\le l(K+1)s/n`$. Further $`l=T-\nu\le T+Q\le T+s`$, $`r\le Q\le s`$ and $`s\le M`$. Put

```math
l^*=T+M,\qquad \omega=\sqrt{1-s/M}\in[0,1],\qquad X=\sqrt{l^*\Lambda},\qquad W=\frac{l^*(K+1)M}{n}.
```

Since $`\Lambda-\kappa s=\Lambda\omega^2`$ and $`s/M=1-\omega^2`$, we get

```math
n\le 2l^*+M+t^2-t+X\omega+W(1-\omega^2).
```

Finally, for $`\omega\in[0,1]`$,

```math
X\omega+W(1-\omega^2)\le\min\Bigl(X+W,\ W+\frac{X^2}{4W}\Bigr),\qquad \frac{X^2}{4W}=\frac{d_2}{4(K+1)} .
```

This contradicts (E4). $`\square`$ (Theorem 1)

## 4. The conditions

With $`G_0=n(k+1-4t)`$, $`M_1=n\Lambda/d_1`$, $`M=n\Lambda/d_2`$, $`l^*=T+M`$, $`W=l^*(K+1)M/n`$:

```math
n-\frac{k^2}{\zeta}\le A^*+T \qquad \text{(E1)}
```

```math
d_1:=G_0-2K\max(A_0,A^*)>0 \qquad \text{(E2)}
```

```math
d_2:=G_0-2K\max(A_0,M_1)>0 \qquad \text{(E3)}
```

```math
n-2l^*-M-t^2+t>W+\min\Bigl(\sqrt{l^*\Lambda},\ \frac{d_2}{4(K+1)}\Bigr) \qquad \text{(E4)}
```

All of these depend only on $`k`$, $`t`$ and $`A^*`$.

## 5. Verification for $`t=\lfloor c\,k^{2/3}\rfloor`$

Since a bound $`R_k(C_4)\le k^2+k+1-t`$ implies the same bound for every smaller $`t`$, it suffices to verify (E1)–(E4) for the largest $`c`$ claimed in each range.

**(a) Even $`k\le10^6`$.** The program [code/quadrilaterals_even.py](code/quadrilaterals_even.py) (integers and rationals only, square roots removed by squaring), with $`A^*`$ a suitable rational multiple of $`k^2`$, checks (E1)–(E4) for every even $`k\le 10^6`$ with $`t\ge1`$. The last failures are: none for $`c=1/8`$; $`k=402`$ for $`c=1/2`$; $`k=1066`$ for $`c=7/10`$; $`k=5360`$ for $`c=4/5`$.

**(b) All larger $`k`$.** Take $`A^*=\tfrac25k^2`$ and $`\theta=t/k`$, and either

- case I: $`c=4/5`$, $`k\ge10^6`$, so $`t\ge 8000`$ and $`\theta\le 0.008`$; or
- case II: $`c=9/10`$, $`k\ge10^8`$, so $`t\ge 8000`$ and $`\theta\le0.00194`$.

Case I covers $`c\le 4/5`$. In both cases $`k^2\le n\le k^2+k`$ and $`\Lambda\le t^2k`$ (as $`t\ge3`$).

- (E1): $`T/A^*\le2.500003\,\theta\le0.02001`$ and $`x\le t\bigl[1+\tfrac1{8000}+2.5(1.000125\,\theta+2\theta/k)\bigr]\le1.021\,t`$. So $`\zeta-1\le 2.500003\,\theta\cdot2.02001+2.5\cdot1.021\,\theta\le7.61\,\theta`$, and with $`1/\zeta\ge 2-\zeta`$: $`n-k^2/\zeta\le k+1-t+7.61\,tk\le7.62\,tk\le0.061\,k^2<A^*`$.
- (E2): $`G_0\ge k^3(1-4\theta)\ge0.968\,k^3`$, $`2KA^*\le0.800001\,k^3`$ and $`A_0\le1.008\,tk<A^*`$. So $`d_1\ge0.167\,k^3`$.
- (E3): $`M_1\le6t^2\le0.048\,tk<A_0`$ and $`2KA_0\le2.0162\,\theta k^3`$, so $`d_2\ge k^3(1-6.017\,\theta)\ge0.95\,k^3`$.
- (E4): $`M\le g\,t^2`$ with $`g=1.000001/(1-6.017\,\theta)`$, and $`l^*\le h\,tk`$ with $`h=1.000001+g\theta`$. As $`n\ge k^2`$, $`W\le (h\,tk)(k+2)(g\,t^2)/k^2\le1.000002\,gh\,t^3\le1.000002\,gh\,c^3k^2`$. Also $`d_2/(4(K+1))\le nk/(4(k+2))<n/4`$. So it suffices that $`\tfrac34k^2>2l^*+M+t^2+W`$.
  - Case I: $`g\le1.0506`$, $`h\le1.00841`$, $`W\le0.5425\,k^2`$, $`2l^*\le0.0162\,k^2`$, $`M+t^2\le0.0002\,k^2`$; the sum is at most $`0.559\,k^2`$.
  - Case II: $`g\le1.0119`$, $`h\le1.00197`$, $`W\le0.7392\,k^2`$, $`2l^*\le0.0039\,k^2`$, $`M+t^2\le0.0001\,k^2`$; the sum is at most $`0.7432\,k^2<0.75\,k^2`$. $`\square`$

The same estimates give every $`c<(3/4)^{1/3}\approx0.9086`$ for all sufficiently large even $`k`$.

## 6. The case $`t=0`$

Colour $`K_n`$, $`n=k^2+k+1`$, with $`k\ge2`$ colours. Some colour class has at least $`n(n-1)/(2k)`$ edges, so average degree at least $`k+1`$. If it has no $`4`$-cycle then, by convexity,

```math
n(n-1)\ge\sum_v d(v)\bigl(d(v)-1\bigr)\ge n(k+1)k=n(n-1),
```

so it is $`(k+1)`$-regular and any two vertices have exactly one common neighbour. By the friendship theorem (Erdős, Rényi, Sós) some vertex has degree $`n-1=k^2+k>k+1`$, a contradiction.

## 7. Sharpness of the one-colour step

Let $`q_0\ge2`$ be a power of $`2`$, $`q=q_0^3`$ and $`k=q`$. In the orthogonal polarity graph $`ER_q`$ (points of $`PG(2,q)`$, $`x\sim y`$ iff $`x\ne y`$ and $`x\cdot y=0`$) delete the set $`S`$ of the $`t=q_0^2+q_0+1`$ points with coordinates in $`GF(q_0)`$. The result has $`n=k^2+k+1-t`$ vertices and no $`4`$-cycle. The $`q+1`$ absolute points have degree $`q`$, the others $`q+1`$; $`S`$ contains $`q_0+1`$ absolute points and spans $`2e(S)=t(q_0+1)-(q_0+1)=q_0(q_0+1)^2`$. Hence

```math
\sigma=(q-q_0)+\bigl[t(q+1)-(q_0+1)\bigr]-q_0(q_0+1)^2=t(q+1)-(2q_0^2+3q_0+1)<t(k+1),
```

and even $`\sigma\le tn/k`$. So the conclusion of Theorem 1 fails at $`t=k^{2/3}+k^{1/3}+1`$ for $`k=8^m`$: an argument that uses a single colour only through $`\sigma`$ cannot give more than order $`k^{2/3}`$, and its constant cannot exceed $`1`$.
