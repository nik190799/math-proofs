# The exact minimum of the five-list problem

Nikhil Kadalge

Worked out with the help of an AI assistant.

## 1. Statement

For a set $`S\subseteq\{1,\dots,5\}`$ with $`1\le|S|\le3`$ (a *support*) let $`x_S\ge0`$ be a weight. Let $`P_5`$ be the set of all such $`x`$ with

- $`\sum_{S\ni i}x_S=1`$ for $`i=1,\dots,5`$, and
- no one or two supports of positive weight have union $`\{1,\dots,5\}`$.

Let $`\Psi(x)=\sum_{\mathcal P}\prod_{S\in\mathcal P}x_S`$, where $`\mathcal P`$ runs over the inclusion-minimal covers of $`\{1,\dots,5\}`$ by distinct supports. The number $`\Omega_{\mathsf S}=\min_{P_5}\Psi`$ was introduced by Allagan, Bobga, Pereyra, Ngwane and Gao [T, Section 7] in their study of the least $`n`$ for which $`K_{\ell+2,n}`$ is not $`\ell`$-choosable.

**Theorem.** Let $`q(p)=1-10p+85p^2-410p^3+1045p^4-1024p^5`$. Then

```math
\Omega_{\mathsf S}=\min_{0\le p\le1/4}q(p)=q(p^*)=0.464246435636\ldots,
```

where $`p^*=0.196924979522\ldots`$ is the only root of $`512p^4-418p^3+123p^2-17p+1`$ in $`[0,\tfrac14]`$. The value $`c^*=\Omega_{\mathsf S}`$ is the only root in $`(0.464246,\,0.464247)`$ of

```math
68719476736\,c^4-138509828368\,c^3+103987291077\,c^2-34562958230\,c+4300634348 .
```

The minimum is attained at exactly one point: all ten pairs have weight $`p^*`$, all five singles $`1-4p^*`$, all triples 0.

**Relation to earlier results.** Y.-J. Lee [L] proved $`\tfrac25\le\Omega_{\mathsf S}\le\tfrac{290695477}{626166288}`$, found the minimum numerically (about $`0.4642464356`$ near $`x_{ij}=0.19692498`$) and named the exact value as open. T. Correia [C] proved $`\Omega_{\mathsf S}>\tfrac{11}{25}`$. What is new here is the proof that the symmetric point is the global minimum, and so the exact value. Neither the limit $`(1-1/e)^2`$ of [T], proved in [L], nor the exact formula in [C] needs it.

## 2. Reduction to polynomials

In a minimal cover each member has a private point, so there are at most 5 members. There are 25, 305, 65 and 1 minimal covers with 2, 3, 4 and 5 members. No cover with two members contains a single. So the second condition on $`P_5`$ only concerns the pairs and triples of positive weight: no two of them have union $`\{1,\dots,5\}`$. Hence $`P_5`$ is the union, over the maximal families $`F`$ of pairs and triples of which no two cover, of the polytopes

```math
\Delta_F=\Bigl\{x_S\ge0\ (S\in F),\quad s_i:=1-\sum_{S\in F,\,S\ni i}x_S\ge0\ (i=1,\dots,5)\Bigr\},
```

where the single $`\{i\}`$ has weight $`s_i`$ and all other weights are 0. There are 76 such families. Each has 10 members, and under renaming of the points they form 6 orbits $`F_0,\dots,F_5`$, where $`F_0`$ is the family of all pairs. On $`\Delta_F`$ the function $`\Psi`$ is a polynomial $`f_F`$ of degree at most 5 in ten variables. As everything is symmetric under renaming, one family of each orbit is enough.

## 3. Certificates

Let $`G`$ be the group of renamings that keep $`F`$, and let $`T`$ be a polynomial invariant under $`G`$. A certificate for $`T\ge0`$ on a region invariant under $`G`$ is an identity

```math
T=\frac1{|G|}\sum_{\pi\in G}\pi\cdot R,\qquad R=\sum_b g_b\,v_b^{\mathsf T}S_bv_b, \tag{1}
```

where each $`g_b`$ is $`\ge0`$ on the region, $`v_b`$ is a vector of integer polynomials and $`S_b`$ is a positive definite rational matrix. Since $`T`$ is invariant, (1) holds if and only if $`T`$ and $`R`$ have the same sum of coefficients on every orbit of monomials under $`G`$. The program checks it in this form. (Nothing about the stabiliser of $`g_b`$ is used.)

## 4. The families with triples

For $`F_1,\dots,F_5`$ there are certificates for $`T=f_F-\tfrac{4643}{10000}`$, where the $`g_b`$ are 1, the $`x_S`$ and the $`s_i`$. So $`\Psi\ge0.4643`$ on these 75 polytopes.

## 5. The family of all pairs

Write $`f=f_{F_0}`$ and $`m=\tfrac1{10}\sum x_{ij}`$. Adding up $`s_i\ge0`$ gives $`0\le m\le\tfrac14`$. If all pairs have weight $`p`$, then $`f=q(p)`$. There are certificates on three regions.

- $`m\le\tfrac{17}{100}`$: $`T=f-\tfrac{4643}{10000}`$, with $`17-10\sum x_{ij}`$ as an additional $`g_b`$.
- $`m\ge\tfrac{43}{200}`$: $`T=f-\tfrac{4643}{10000}`$, with $`20\sum x_{ij}-43`$ as an additional $`g_b`$.
- $`\tfrac{17}{100}\le m\le\tfrac{43}{200}`$: $`T=f-q(m)`$, with $`10\sum x_{ij}-17`$ and $`43-20\sum x_{ij}`$ as additional $`g_b`$. Here $`T`$ vanishes on the whole line on which all pairs have the same weight, and so do all entries of the $`v_b`$.

So $`f\ge0.4643`$ in the first two regions and $`f(x)\ge q(m)`$ in the third.

## 6. One variable

We have $`q'(p)=-10\,(512p^4-418p^3+123p^2-17p+1)`$. The quartic is positive at 0, negative at $`\tfrac14`$, and by Sturm's theorem has exactly one root $`p^*`$ between. So $`q`$ decreases up to $`p^*`$ and then increases, and its minimum on $`[0,\tfrac14]`$ is $`c^*=q(p^*)`$. Bisection gives $`\tfrac{17}{100}\lt p^*\lt\tfrac{43}{200}`$, the digits above and $`c^*\lt0.4643`$. The polynomial for $`c^*`$ in the theorem, with $`c=q(p)`$ inserted, is divisible by the quartic. By Sturm's theorem it has one root in the stated interval.

## 7. Conclusion

*Lower bound.* By Sections 4 to 6, $`\Psi\ge\min(0.4643,\,c^*)=c^*`$ on $`P_5`$.

*Attained.* The point in the theorem lies in $`P_5`$, because two pairs never cover five points and $`1-4p^*>0`$. Its value is $`q(p^*)=c^*`$.

*Uniqueness.* Let $`\Psi(x)=c^*`$. As $`c^*\lt0.4643`$, Section 4 shows that $`x`$ lies in $`\Delta_{F_0}`$, and Section 5 that it lies in the third region there, and $`c^*=f(x)\ge q(m)\ge c^*`$ gives $`m=p^*`$ and $`T(x)=0`$. Then every term in (1) is 0 at $`x`$. For $`g_b=1`$ the matrix $`S_b`$ is positive definite, so all entries of $`v_b`$ and of its images under $`G`$ vanish at $`x`$. The program checks that each $`x_{ij}-m`$ is a rational linear combination of these entries. So all $`x_{ij}`$ equal $`p^*`$. ∎

## 8. The program

Run `python3 check.py` (Python 3.9 or later, standard library only, about 30 seconds). It rebuilds the covers, the 76 families and the polynomials from the definition, checks the 8 certificates in [certs/](certs/) and the statements of Section 6 in exact arithmetic. The last line must begin with `ALL OK`.

## 9. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. A second program (not included here), written separately, multiplied out all 8 identities in full and confirmed them, with a different test for positive definiteness.

## References

- [T] J. Allagan, B. Bobga, K. Pereyra, F. F. Ngwane, S. Gao, *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, arXiv:2612.00371 (2026).
- [L] Y.-J. Lee, *Resolution of the Deficit-2 Choice-Number Threshold Conjecture*, Zenodo (2026), [doi:10.5281/zenodo.24837339](https://doi.org/10.5281/zenodo.24837339).
- [C] T. Correia, *The third choice-number threshold and DP-coloring of complete bipartite graphs*, Zenodo (2026), [doi:10.5281/zenodo.25260769](https://doi.org/10.5281/zenodo.25260769).
