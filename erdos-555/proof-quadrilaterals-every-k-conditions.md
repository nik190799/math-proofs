# The numerical conditions for the bound with k^(3/5)

This is Section 9 of [proof-quadrilaterals-every-k.md](proof-quadrilaterals-every-k.md). The notation, the table of rows $`(c,k_0)`$ and the conditions (C1)–(C12) are those of that file; section numbers below 9 refer to it. Not peer reviewed; no human expert has read it.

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
