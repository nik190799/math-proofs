# Lower bounds for n(5), n(6), n(7) and n(8)

Nikhil Kadalge

Worked out with the help of an AI assistant.

Let $`n(k)`$ be the least number of vertices of a bipartite graph that is not $`k`$-choosable ([Erdős problem 629](https://www.erdosproblems.com/629)).

**Theorem.** $`n(5)\ge65`$, $`n(6)\ge135`$, $`n(7)\ge280`$ and $`n(8)\ge581`$.

For example, every bipartite graph on at most 64 vertices can be coloured from any lists of 5 colours. The proof is by hand up to a finite computation, which the programs in this folder carry out in exact integers.

| $`k`$ | here | best earlier lower bound found | by |
|---|---|---|---|
| 5 | **65** | 53 | Plasma AI [P] |
| 6 | **135** | 113 | [P] |
| 7 | **280** | 237 | [P] |
| 8 | **581** | 320 | Ivaj1 [I] |

The bounds of [P] are by hand and not peer reviewed; those of [I] are proved in Lean 4 (for $`k=5,6,7`$ they are 48, 89 and 168). For an upper bound, $`n(5)\le102`$ [HMT].

**What is known and what is new.** The method is known for Property B, that is, for one family of $`k`$-sets in place of two. That a point must be last in one set and first in another is Pluhár's idea [Pl]. Cherkashin and Kozik [CK] place the points at independent uniform times and integrate over the time of that point. Grill and Linzmayer [GL] take, at that point, the least of three bounds, for the whole family at once. Ledesma Márquez [L] (18 December 2026) bounds the probability for each point by its degree, with the correlation inequality, sums over the points, and limits the sum by the inequality on pairs of sets that corresponds to Lemma 1. Lemmas 4 and 7 below, which use matched pairs and small blocks of intersecting sets with Harris' inequality, are close to the matched pairs and stars in [L]. The results of [L] are lower bounds for the least number $`m(k)`$ of sets in a $`k`$-uniform family without Property B, among them $`m(5)\ge37`$ and $`m(8)\ge300`$. As $`n(k)\ge m(k)`$, they are also bounds for $`n(k)`$, but smaller than those in the table. What I have not found elsewhere is the version for two families, with a degree on each side, Lemmas 5 and 6 in this form, and the resulting values for $`n(k)`$.

Two remarks for comparison. The criterion of [P] is stated there for $`k\le7`$; evaluated for $`k=8`$ it gives about 495. And by my own unchecked estimate, joining the criterion of [P] with a correlation step of Radhakrishnan and Srinivasan [RS] would give about 54, 114, 239 and 501 for $`k=5,6,7,8`$.

*Correction (24 December 2026).* An earlier version of this note did not mention [L], and wrongly said that the use of the correlation inequality for the lists through one colour and the inequality on pairs had not been found elsewhere.

## 1. Jams

A *list* is a $`k`$-set of colours. A pair $`(L,R)`$ of finite sets of lists is a *jam* if for every painting of the colours red or blue some list of $`L`$ is all blue or some list of $`R`$ is all red. Then $`n(k)`$ is the least $`|L|+|R|`$ over all jams. (Suppose the vertices of a bipartite graph have lists, and let $`L`$ and $`R`$ be the sets of lists on its two sides. A painting in which no list of $`L`$ is all blue and none of $`R`$ all red gives a proper colouring: the left vertices take red colours, the right ones blue. Conversely, put the lists of a jam on the two sides of a complete bipartite graph. From a proper colouring, painting the colours used on the left red and all others blue would give such a painting.) If $`(L,R)`$ is a jam, so is $`(R,L)`$.

Suppose there is a jam with $`|L|+|R|\le N`$. Take one with the fewest colours, say $`v`$. Each colour lies in some list, for otherwise it could be dropped. Let $`l_c`$ and $`r_c`$ be the numbers of lists of $`L`$ and of $`R`$ that contain the colour $`c`$.

- (a) *Any two colours lie in a common list.* Otherwise identify them. Every list keeps $`k`$ colours, the numbers of lists do not grow, and the result is a jam with fewer colours. So $`(k-1)(l_c+r_c)\ge v-1`$.
- (b) $`\sum_cl_c=k|L|`$ and $`\sum_cr_c=k|R|`$. Counting pairs of colours, $`v(v-1)\le k(k-1)N`$ by (a). Since each $`l_c+r_c`$ is an integer, also $`v\lceil(v-1)/(k-1)\rceil\le kN`$.
- (c) *First moment.* If $`s`$ colours chosen at random are painted red, a list of $`L`$ fails with probability $`\binom{v-k}{s}/\binom vs`$ and a list of $`R`$ with probability $`\binom{v-k}{s-k}/\binom vs`$. For a jam the sum over all lists is at least 1. Replacing $`(L,R)`$ by $`(R,L)`$ if necessary, $`|L|\le|R|`$, so this sum is at most the larger of $`N\binom{v-k}{s-k}/\binom vs`$ and $`\tfrac N2\bigl(\binom{v-k}{s}+\binom{v-k}{s-k}\bigr)/\binom vs`$.
- (d) $`v\ge2k-1`$, since for $`v\le2k-2`$ one can paint at most $`k-1`$ colours red and at most $`k-1`$ blue.

## 2. The order inequality

Put the colours in random order: give them independent uniform times in $`[0,1]`$. Go through them in this order. Paint $`c`$ red if $`c`$ is the last colour of some list of $`L`$ all of whose other colours are blue, and otherwise blue. No list of $`L`$ ends all blue, because its last colour would have been painted red. So for a jam some $`f\in R`$ is all red. Let $`c`$ be its first colour. As $`c`$ is red, it is the last colour of some $`e\in L`$. So all of $`e\setminus c`$ comes before $`c`$ and all of $`f\setminus c`$ after it. In particular $`e\cap f=\{c\}`$.

Let $`E`$ be the set of colours before $`c`$, and let $`B_c`$ be the event that there are $`e\in L`$, $`f\in R`$ containing $`c`$ with $`e\setminus c\subseteq E`$ and $`(f\setminus c)\cap E=\emptyset`$. For a jam one of the $`B_c`$ always happens, so

```math
\sum_c\Pr[B_c]\ge1. \tag{1}
```

Given that $`c`$ has time $`t`$, the set $`E`$ contains each other colour independently with probability $`t`$. The event that some $`e\setminus c`$ lies in $`E`$ is increasing in $`E`$, and the event that some $`f\setminus c`$ misses $`E`$ is decreasing. By Harris' inequality the probability of both is at most the product. The event that no $`e\setminus c`$ lies in $`E`$ is an intersection of decreasing events, so again by Harris its probability is at least $`(1-t^{k-1})^{l}`$ with $`l=l_c`$. The same holds for the other side. With $`r=r_c`$ we get

```math
\Pr[B_c\mid t]\le H_{l,r}(t):=\bigl(1-(1-t^{k-1})^{l}\bigr)\bigl(1-(1-(1-t)^{k-1})^{r}\bigr). \tag{2}
```

Let $`s_c`$ be the number of pairs $`(e,f)\in L\times R`$ with $`e\cap f=\{c\}`$. For each of them $`e\setminus c`$ and $`f\setminus c`$ are disjoint, so

```math
\Pr[B_c\mid t]\le s_c\,\bigl(t(1-t)\bigr)^{k-1},\qquad \Pr[B_c]\le s_cW,\quad W=\frac{((k-1)!)^2}{(2k-1)!}. \tag{3}
```

Each pair $`(e,f)`$ is counted for at most one $`c`$, so $`\sum_cs_c\le|L||R|`$. With (1) and (3) this gives $`|L||R|\ge1/W`$, which is 630 for $`k=5`$.

## 3. A short proof of weaker bounds

Let $`\mu\ge0`$. For integers $`l,r\ge0`$ let $`\varphi(l,r)`$ be the maximum over $`0\le s\le lr`$ of $`\int_0^1\min\bigl(H_{l,r}(t),s(t(1-t))^{k-1}\bigr)dt-\mu s`$, and let $`\psi(d)`$ be the maximum of $`\varphi(l,r)`$ over $`l+r=d`$. Then

```math
\sum_c\Pr[B_c]\le\mu\sum_cs_c+\sum_c\psi(l_c+r_c)\le\mu\Bigl\lfloor\frac{N^2}4\Bigr\rfloor+\sum_c\psi(l_c+r_c).
```

For any $`\alpha\ge0`$ let $`\gamma`$ be the maximum of $`\psi(d)-\alpha d`$ over the integers $`d`$ with $`(v-1)/(k-1)\le d\le N`$. By (a) and (b) the last sum is at most $`\alpha kN+v\gamma`$. So by (1) our jam cannot have $`v`$ colours if

```math
\mu\Bigl\lfloor\frac{N^2}4\Bigr\rfloor+\alpha kN+v\gamma\lt1. \tag{4}
```

The program [short/check.py](short/check.py) goes through all $`v\ge2k-1`$ allowed by (b). It uses (c) or (4) for each, with upper bounds for $`\psi(d)`$ from [short/psi.c](short/psi.c). These are computed in integers, on 4000 intervals of $`[0,1]`$, with all roundings upwards. For $`N=242`$, $`k=7`$ the largest value is 0.99667, and for $`N=502`$, $`k=8`$ it is 0.99666. This proves $`n(7)\ge243`$ and $`n(8)\ge503`$. For $`k=6`$ the same method gives $`n(6)\ge118`$, and for $`k=5`$ it gives 58 (not in the program). The rest of the note improves all four. It does not use this section.

## 4. The inequality on pairs, and the linear test

From here on $`m=k-1`$. The lemmas hold for every $`k`$. The numbers in Sections 4 to 7 are for $`k=5`$ and $`N=64`$; Section 8 treats $`k=6,7,8`$. In Sections 4 to 7 *the program* is [check.py](check.py).

*Palettes.* By (c) with $`s=9`$ there is no jam with $`v=18`$ colours (the sum is at most 0.942). The same follows for fewer colours, as unused colours may be added in (c). By (b), $`v\le35`$. So $`19\le v\le35`$.

*Exactly $`N`$ lists.* Adding further $`k`$-subsets of the $`v`$ colours to $`L`$ or $`R`$ keeps a jam and keeps (a). So we may assume $`|L|+|R|=N`$, and $`|L|\le|R|`$. By the end of Section 2, $`|L|\ge13`$.

**Lemma 1.** $`\sum_c\bigl((k-2)s_c+l_cr_c\bigr)\le(k-1)|L||R|+|L\cap R|\le(k-1)|L||R|+\min(|L|,|R|)`$.

*Proof.* $`\sum_cl_cr_c`$ is the sum of $`|e\cap f|`$ over all pairs $`(e,f)\in L\times R`$. So a pair with $`|e\cap f|=i`$ contributes $`i`$ to the left side, and $`k-2`$ more if $`i=1`$. This is at most $`k-1`$ for $`i\le k-1`$. It is $`k`$ for $`i=k`$, that is, for $`e=f`$. ∎

*The test.* Let $`\mathrm{cost}(l,r,s)`$ be an upper bound for $`\Pr[B_c]`$ for every colour with $`l_c=l`$, $`r_c=r`$, $`s_c=s`$. Let $`p,q`$ be any numbers, $`\mu\ge0`$, and let $`\rho`$ be the maximum of

```math
\mathrm{cost}(l,r,s)-pl-qr-\mu\bigl((k-2)s+lr\bigr)
```

over all $`l\le|L|`$, $`r\le|R|`$ with $`m(l+r)\ge v-1`$ and $`0\le s\le lr`$. As there are exactly $`v`$ colours, (b) and Lemma 1 give

```math
\sum_c\Pr[B_c]\le v\rho+pk|L|+qk|R|+\mu\bigl((k-1)|L||R|+\min(|L|,|R|)\bigr). \tag{5}
```

If the right side is less than 1, our jam cannot have these $`v`$, $`|L|`$, $`|R|`$. The numbers $`p,q,\mu`$ for every case are in the certificate files. It remains to describe the costs.

*Slices and times.* Fix $`c`$, let $`n=v-1`$ be the number of other colours, and call $`e\setminus c`$ for $`e\in L`$ with $`c\in e`$ the *left tails* and $`f\setminus c`$ the *right tails* at $`c`$. They are $`m`$-sets, and those of one side are distinct. We bound two kinds of quantities:

- $`h_j=\Pr[B_c\mid|E|=j]`$, where $`E`$ is a uniform $`j`$-subset of the $`n`$ colours;
- $`H(t)=\Pr[B_c\mid t]`$, where $`E`$ contains each of the $`n`$ colours independently with probability $`t`$.

In both cases let $`P_u`$ be the probability that a given $`u`$-set lies in $`E`$, so $`P_u=\binom{n-u}{j-u}/\binom nj`$ or $`P_u=t^u`$.

## 5. One side: some tail lies in E

**Lemma 2.** Let $`0\le\beta\le1`$, $`\kappa\ge0`$ and $`1\le x-\beta\binom x2+\kappa\binom x3`$ for $`x=1,\dots,q`$. Then for any events $`A_1,\dots,A_q`$

```math
\Pr\Bigl[\bigcup A_i\Bigr]\le\sum_i\Pr[A_i]-\beta\sum_{i\lt j}\Pr[A_iA_j]+\kappa\sum_{i\lt j\lt h}\Pr[A_iA_jA_h].
```

*Proof.* Let $`x`$ be the number of events that happen and take the expected value. For $`x=0`$ both sides are 0. ∎

For $`q\ge2`$, $`\beta=2/q`$, $`\kappa=0`$ the condition holds, as $`x-x(x-1)/q-1=(x-1)(q-x)/q`$.

**Lemma 3 (slices).** Let $`q`$ different tails lie among $`n\ge2m`$ colours. Let $`X`$ be a lower bound for the sum of $`P_{|a\cup b|}-P_{2m}`$ over the pairs of tails $`a,b`$. Let $`\beta,\kappa`$ be as in Lemma 2 and $`0\le\theta\le1`$, where $`\kappa=0`$ and $`\theta=1`$ if $`q\le2`$. For three different $`m`$-sets with pairwise intersections of sizes $`q_1,q_2,q_3`$ and a union of size $`u`$ let

```math
\kappa P_u-\frac{\beta(1-\theta)}{q-2}\sum_{i=1}^3\bigl(P_{2m-q_i}-P_{2m}\bigr)\le A
```

hold in all possible cases, with $`A\ge0`$. Then the probability that some tail lies in $`E`$ is at most

```math
qP_m-\beta\tbinom q2P_{2m}-\beta\theta X+\tbinom q3A .
```

*Proof.* In Lemma 2 write $`P_{|a\cup b|}=P_{2m}+(P_{|a\cup b|}-P_{2m})`$. Use the part $`\theta`$ of the second terms for $`X`$, and divide the part $`1-\theta`$ equally among the $`q-2`$ triples that contain the pair. ∎

*The number $`X`$.* The $`q`$ tails fill $`qm`$ places among $`n`$ colours. So the sum of $`|a\cap b|`$ over the pairs is at least the number $`T`$ that one gets when all colours are used as equally as possible. The gain $`P_{2m-i}-P_{2m}`$ is a convex function of the size $`i`$ of the intersection (the program checks this). So the sum of the gains is least when $`T`$ is distributed as evenly as possible over the pairs, and this value is $`X`$.

The program takes the least bound over several $`\beta`$, each with the least $`\kappa`$, and $`\theta\in\{0,\tfrac12,1\}`$. For $`n\lt2m`$ it uses $`qP_m`$. Then it replaces the bound for $`q`$ by the largest bound for at most $`q`$ tails. Call the result $`U_n(q,j)`$; it does not decrease in $`q`$.

**Lemma 4 (times).** Let $`0\lt t\lt1`$, let $`T`$ be as above, and $`K=\lceil T/(q-1)\rceil`$ for even $`q`$, $`K=\lceil T/q\rceil`$ for odd $`q`$. The probability that none of $`q`$ tails lies in $`E`$ is at least $`(1-t^m)^q`$ times the least product of factors

```math
\frac{1-2t^m+t^{2m-i}}{(1-t^m)^2}
```

over sequences of numbers $`i\in\{1,\dots,m-1\}`$ with sum at least $`K`$.

*Proof.* The pairs of tails can be divided into $`q-1`$ perfect matchings if $`q`$ is even, and into $`q`$ matchings that leave out one tail each if $`q`$ is odd. So in some matching the sizes of the intersections add up to at least $`K`$. The events that neither tail of a pair lies in $`E`$ are decreasing. By Harris' inequality the probability in question is at least the product of their probabilities, and of $`1-t^m`$ for a tail left out. A pair with intersection of size $`i`$ has probability $`1-2t^m+t^{2m-i}`$. The factor above is at least 1, and it is 1 for $`i=0`$. ∎

Let $`V_n(q,t)`$ be the resulting upper bound for the probability that some tail lies in $`E`$, again made nondecreasing in $`q`$.

## 6. Both sides

Let $`l,r,s`$ be the numbers for $`c`$. We use the following bounds.

1. $`H(t)\le V_n(l,t)\,V_n(r,1-t)`$, by Harris' inequality as in Section 2.
2. $`h_j\le U_n(l,j)`$ and $`h_j\le U_n(r,n-j)`$, since the complement of $`E`$ is a uniform $`(n-j)`$-subset.
3. $`h_j\le s\binom{n-2m}{j-m}/\binom nj`$, as in (3).
4. A sum over the left lists, Lemma 5 below, and the same with the two sides, and $`E`$ and its complement, exchanged.

For a left list $`e`$ at $`c`$ let $`s_e`$ be the number of right lists $`f`$ with $`e\cap f=\{c\}`$, and $`z_e=r-s_e`$. So $`\sum_es_e=s`$. Let $`C_e`$ be the event that $`e\setminus c\subseteq E`$ and one of these $`s_e`$ right tails misses $`E`$. Then $`B_c`$ is the union of the $`C_e`$. Let $`U(x)`$ be the bound of Section 5 for the probability that one of $`x`$ right tails outside $`e`$ misses $`E`$, given $`e\setminus c\subseteq E`$. These tails lie among $`n-m`$ colours, so $`U(x)`$ is $`U_{n-m}(x,n-j)`$ for slices and $`V_{n-m}(x,1-t)`$ for times. Put $`D(x)=U(x)-U(r-x)`$.

**Lemma 5.** Let $`l\ge3`$, let $`\beta,\kappa`$ be as in Lemma 2 with $`q=l`$, and let $`\tfrac\beta2(l-1)P_{m+1}\le P_m`$. Then

```math
\Pr[B_c]\le\sum_e\Bigl(P_mU(s_e)-\frac\beta2(l-1)P_{2m}D(s_e)\Bigr)+\sum G ,
```

where the last sum is over the triples of left tails. For a triple with intersections of sizes $`q_{12},q_{13},q_{23}`$, a union of size $`u`$, and numbers $`z_1,z_2,z_3`$,

```math
G=\kappa P_uY-\frac\beta{l-2}\sum_{i\lt j}\bigl(P_{2m-q_{ij}}-P_{2m}\bigr)\max\Bigl(0,\frac{D(r-z_i)+D(r-z_j)}2\Bigr).
```

Here $`Y`$ is an upper bound for the probability that one of $`r-\max z_i`$ right tails misses $`E`$, given that a $`u`$-set disjoint from these tails lies in $`E`$. For $`\kappa=0`$ the triples are left out, $`l\ge1`$ is enough, and $`P_{m+1}`$ in the condition may be replaced by $`P_{2m}`$.

*Proof.* Let $`p_e`$ be the probability of $`C_e`$ given $`e\setminus c\subseteq E`$. So $`\Pr[C_e]=P_mp_e`$ and $`p_e\le U(s_e)`$.

*Two events.* Let $`u`$ be the size of the union of the two left tails for $`e`$ and $`e'`$. Suppose first only that $`e\setminus c\subseteq E`$. Of the $`s_e`$ right lists counted for $`e`$ at most $`z_{e'}`$ are not counted for $`e'`$, and one of those misses $`E`$ with probability at most $`U(z_{e'})`$. So a right tail counted for both $`e`$ and $`e'`$ misses $`E`$ with probability at least $`p_e-U(z_{e'})`$. This does not decrease if $`e'\setminus c\subseteq E`$ is also required. For times the condition is independent of the tails in question, which avoid $`e'`$. For slices, start with the complement of $`E`$, a uniform $`(n-j)`$-subset of the colours outside $`e`$. Move its elements in $`e'`$ to random unused colours outside $`e\cup e'`$. This gives a uniform $`(n-j)`$-subset of the colours outside $`e\cup e'`$, and a tail that avoids $`e'`$ and lay in the complement before still does. Hence $`\Pr[C_eC_{e'}]\ge P_u\max(0,Q)`$, where $`Q`$ is the mean of $`p_e-U(z_{e'})`$ and $`p_{e'}-U(z_e)`$.

*Three events.* If $`C_1,C_2,C_3`$ all happen, some right tail misses $`E`$ and so avoids all three left tails. At most $`r-\max z_i`$ right lists have such a tail. So the probability is at most $`P_uY`$.

*Sum.* Apply Lemma 2, and write $`P_u=P_{2m}+(P_u-P_{2m})`$ for each pair. In the first part use $`Q`$ in place of $`\max(0,Q)`$. Summed over the pairs this gives $`-\tfrac\beta2(l-1)P_{2m}\sum_e(p_e-U(z_e))`$. Divide the second part among the $`l-2`$ triples that contain the pair. The bound so obtained does not decrease in any $`p_e`$, because its slope is at least $`P_m-\tfrac\beta2\sum_{e'}P_{|(e\cup e')\setminus c|}\ge P_m-\tfrac\beta2(l-1)P_{m+1}\ge0`$. So $`p_e`$ may be replaced by $`U(s_e)`$, and then $`U(s_e)-U(z_e)=D(s_e)`$. If there are no triples, only $`P_{2m}`$ occurs in the slope. ∎

*Evaluation.* Let $`\hat\phi`$ be the least concave function on $`[0,r]`$ that is at least $`\phi(x)=P_mU(x)-\tfrac\beta2(l-1)P_{2m}D(x)`$ at the integers. Then $`\sum_e\phi(s_e)\le l\,\hat\phi(s/l)`$. Let $`z=lr-s=\sum_ez_e`$. If $`A,B\ge0`$ and $`G\le A+B(z_1+z_2+z_3)`$ in all cases with $`z_1+z_2+z_3\le z`$, then the triples contribute at most $`\binom l3A+\binom{l-1}2Bz`$. The program uses triples only for $`z\le12`$.

## 7. Putting the bounds together

Let $`u_j`$ be the least of the bounds for $`h_j`$, and $`\overline H(t)`$ the least of the bounds for $`H(t)`$. We have $`\Pr[B_c]=\frac1{n+1}\sum_{j=0}^nh_j`$ and $`H(t)=\sum_jb_j(t)h_j`$ with $`b_j(t)=\binom njt^j(1-t)^{n-j}`$. So for any weights $`y_t\ge0`$

```math
\Pr[B_c]\le\sum_ty_t\overline H(t)+\sum_{j=0}^n\max\Bigl(0,\frac1{n+1}-\sum_ty_tb_j(t)\Bigr)u_j. \tag{6}
```

The program uses $`t=i/32`$. The weights are in the certificate files, and $`\mathrm{cost}(l,r,s)`$ is the least value of (6) over them. Reversing the order shows that $`\mathrm{cost}(l,r,s)`$ is also a bound for $`(r,l,s)`$. If $`l`$ or $`r`$ is large, the program uses only bounds 1, 2 and $`h_j\le lP_mU(r)`$ with its mirror image. This gives a bound $`g(l,r)`$ that does not depend on $`s`$. Together with $`\Pr[B_c]\le sW`$ it is then enough in the test of Section 4 to take $`s=\lfloor g/W\rfloor`$ with the value $`g`$, provided $`\mu(k-2)\le W`$, which the program checks.

**Result.** For $`k=5`$, $`N=64`$ the right side of (5) is less than 1 in all cases $`19\le v\le35`$, $`13\le|L|\le32`$; the largest value is 0.99990, at $`v=24`$. So $`n(5)\ge65`$. ∎

## 8. The bounds for k = 6, 7 and 8

Let $`N=134,\ 279,\ 580`$ for $`k=6,7,8`$, and again $`m=k-1`$ and $`n=v-1`$. Here we use times only, and a simpler test.

*One price.* Take $`p=q\ge0`$ in (5). As $`p,\mu\ge0`$, the right side does not decrease in $`|L|+|R|`$, and for a given sum it is largest for $`|L|=\lfloor(|L|+|R|)/2\rfloor`$. So our jam, with $`|L|+|R|\le N`$, cannot have $`v`$ colours if

```math
v\rho+pkN+\mu\Bigl((k-1)\Bigl\lfloor\frac{N^2}4\Bigr\rfloor+\Bigl\lfloor\frac N2\Bigr\rfloor\Bigr)\lt1, \tag{7}
```

where $`\rho`$ is at least $`\mathrm{cost}(l,r,s)-p(l+r)-\mu((k-2)s+lr)`$ for all $`l+r\le N`$ with $`m(l+r)\ge v-1`$ and all $`0\le s\le lr`$. Reversing the order shows that a bound for $`(l,r,s)`$ is also one for $`(r,l,s)`$, so $`l\le r`$ is enough. For $`l=0`$ or $`r=0`$ the cost is 0.

*Nodes.* We use (6) with $`u_j=1`$. The times $`t`$ are rational numbers near the nodes of a Gauss rule with $`\lceil v/2\rceil`$ or $`\lceil v/2\rceil+1`$ nodes, so the last sum in (6) is almost 0; the program computes it exactly. If there are two such rules, the smaller result counts.

**Lemma 6.** Let $`a=t^m`$. Let $`U`$ be a nondecreasing concave function on $`0,1,2,\dots`$ with $`U(0)=0`$ such that, at time $`t`$, one of $`x`$ right tails among $`n-m`$ colours misses $`E`$ with probability at most $`U(x)`$. For $`l,r\ge1`$ put

```math
\Phi(x)=a\,U(x)-\frac{l-1}l\,a^2\bigl(U(x)-U(r-x)\bigr)\qquad(x=0,\dots,r),
```

and let $`\Phi`$ be linear in between. Then $`\Pr[B_c\mid t]\le l\,\Phi(s/l)`$.

*Proof.* For $`l=1`$ this is $`\Pr[B_c\mid t]\le a\,U(s)`$. For $`l\ge2`$ use Lemma 5 with $`\beta=2/l`$ and $`\kappa=0`$. The condition on the slope is $`\frac{l-1}la\le1`$. This gives $`\Pr[B_c\mid t]\le\sum_e\Phi(s_e)`$. In $`\Phi(x)=\bigl(a-\frac{l-1}la^2\bigr)U(x)+\frac{l-1}la^2U(r-x)`$ both coefficients are at least 0, so $`\Phi`$ is concave, and the sum is at most $`l\,\Phi(s/l)`$. ∎

**Lemma 7.** Let $`P_u=t^u`$ and $`2\le g\le4`$. Let

```math
b_g=1-gP_m+\tbinom g2P_{2m}-\tbinom g3P_{3m},
```

and let $`\lambda_g\ge0`$ be such that for any three different $`m`$-sets that are not pairwise disjoint, with pairwise intersections of sizes $`q_1,q_2,q_3`$ and a union of size $`u`$,

```math
\sum_{i=1}^3\bigl(P_{2m-q_i}-P_{2m}\bigr)-(g-2)\bigl(P_u-P_{3m}\bigr)\ge\lambda_g(q_1+q_2+q_3);
```

for $`g=2`$ let $`\lambda_2=P_{2m-1}-P_{2m}`$ instead. If the sizes of the pairwise intersections of $`g`$ different tails add up to $`\tau`$, then none of them lies in $`E`$ with probability at least $`b_g+\lambda_g\tau`$.

*Proof.* The probability is at least $`1-S_1+S_2-S_3`$, where $`S_i`$ is the sum of the probabilities that $`i`$ given tails lie in $`E`$. Compare $`S_2`$ and $`S_3`$ with their values for disjoint tails. For $`g=2`$ the gain $`P_{2m-i}-P_{2m}`$ is convex in $`i`$ and so at least $`i\lambda_2`$. For $`g\ge3`$ divide the gain of each pair equally among the $`g-2`$ triples that contain it, and add up the inequality over the triples. Each pair is counted $`g-2`$ times on both sides. ∎

*Many tails.* Let there be $`q`$ tails, and let $`T`$ be the lower bound of Section 5 for the sum of all $`|a\cap b|`$. Divide the tails at random into $`\lfloor q/g\rfloor`$ blocks of $`g`$ and one block of $`e=q-g\lfloor q/g\rfloor`$. In some division the intersections within the blocks add up to at least

```math
K=\Bigl\lceil T\,\frac{\lfloor q/g\rfloor\binom g2+\binom e2}{\binom q2}\Bigr\rceil .
```

By Harris' inequality the probability that no tail lies in $`E`$ is at least the product over the blocks. If all $`b_i\gt0`$ and $`\lambda_i\ge0`$ for the block sizes used, this is at least $`(1+K\min\lambda_i/b_i)\prod b_i`$, where the minimum is over the block sizes at least 2, and $`b_1=1-P_m`$. The program takes the best $`g`$, and $`(1-P_m)^q`$ if that is better. It lowers the values so that they do not increase in $`q`$, and replaces them by the greatest convex function below them. One minus the result is the function $`U`$ in Lemma 6 (with $`1-t`$ in place of $`t`$), among $`n-m`$ colours. For the two factors in Harris' product the same is done among $`n`$ colours.

*The test.* The cost is the lesser of $`sW`$, by (3), and the value of (6), where $`\overline H(t)`$ is the least of Harris' product, $`s\,(t(1-t))^m`$, the bound of Lemma 6, and the same with the two sides exchanged. Before that the bound of Lemma 6 is raised so that it does not decrease in $`s`$. The program requires $`\mu(k-2)\le W`$, and searches $`s`$ in blocks, which the monotonicity allows.

**Result.** By (c) and (b) the open cases are $`27\le v\le61`$ for $`k=6`$, $`33\le v\le108`$ for $`k=7`$ and $`43\le v\le178`$ for $`k=8`$. In all of them the left side of (7) is less than 1. The largest values are 0.99940 at $`v=32`$, 0.99582 at $`v=43`$ and 0.99918 at $`v=60`$. So $`n(6)\ge135`$, $`n(7)\ge280`$ and $`n(8)\ge581`$. ∎

## 9. The programs

| command | proves | time |
|---|---|---|
| `python3 check.py cert_k5.json` | $`n(5)\ge65`$ | about 1 minute |
| `python3 k678/check.py k678/cert_k6.json 4` | $`n(6)\ge135`$ | a few seconds |
| `python3 k678/check.py k678/cert_k7.json 4` | $`n(7)\ge280`$ | about 1 minute |
| `python3 k678/check.py k678/cert_k8.json 4` | $`n(8)\ge581`$ | about 6 minutes |
| `python3 short/check.py` | the weaker bounds of Section 3 | about 15 seconds |

The first four need Python 3.9 or later with numpy, the last gcc instead of numpy. The 4 is the number of processes. The last line must be `PROVED: n(5) >= 65` and so on, and `ALL OK` for the last program. The programs find the cases themselves and recompute every bound, in integers, with every rounding in the safe direction. [bounds.py](bounds.py) belongs to Sections 5 to 7, [cells.py](cells.py) to the test of Section 4, and [k678/check.py](k678/check.py) to Section 8. From the certificate files they take only nodes, weights, the block sizes $`g`$ to try, the numbers $`p,q,\mu`$, the values of $`\beta`$ to try, the range of $`(l,r)`$ for which all bounds are used, and a starting value for $`\rho`$, which cannot make the result too small.

## 10. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. For each $`k`$ a second program (not included here), written separately in C++ from the text, reproduced the largest value for every $`v`$, to within 0.000002 (in integers for $`k=5`$, in floating point for $`k=6,7,8`$). The bounds for $`\Pr[B_c]`$ were also compared with exact enumeration in several thousand small cases.

## References

- [CK] D. Cherkashin, J. Kozik, *A note on random greedy coloring of uniform hypergraphs*, Random Structures & Algorithms 47 (2015), arXiv:1310.1368.
- [GL] K. Grill, D. Linzmayer, *Improved Lower Bounds for Property B*, arXiv:2403.05674.
- [HMT] D. Hanson, G. MacGillivray, B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996), 183–192.
- [I] Ivaj1, *erdos-629-lower-bounds*, [github.com/Ivaj1/erdos-629-lower-bounds](https://github.com/Ivaj1/erdos-629-lower-bounds) (December 2026).
- [L] A. Ledesma Márquez, *Improved Lower Bounds for Property B at Small Uniformities and Local Obstructions around the Abbott–Hanson Hypergraph*, [doi:10.5281/zenodo.25378480](https://doi.org/10.5281/zenodo.25378480) (18 December 2026), with Lean 4 proofs at [github.com/AbrahamCete/erdos-901-lean](https://github.com/AbrahamCete/erdos-901-lean).
- [P] Plasma AI, *Erdős wiki*, lemma L277, [github.com/plasma-ai/erdos](https://github.com/plasma-ai/erdos) (November 2026).
- [Pl] A. Pluhár, *Greedy colorings of uniform hypergraphs*, Random Structures & Algorithms 35 (2009).
- [RS] J. Radhakrishnan, A. Srinivasan, *Improved bounds and algorithms for hypergraph 2-coloring*, Random Structures & Algorithms 16 (2000).
