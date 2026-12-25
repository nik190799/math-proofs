# Lower bounds for n(5), n(6), n(7) and n(8)

Nikhil Kadalge

Worked out with the help of an AI assistant.

Let $`n(k)`$ be the least number of vertices of a bipartite graph that is not $`k`$-choosable ([Erdős problem 629](https://www.erdosproblems.com/629)).

**Theorem.** $`n(5)\ge68`$, $`n(6)\ge141`$, $`n(7)\ge294`$ and $`n(8)\ge611`$.

For example, every bipartite graph on at most 67 vertices can be coloured from any lists of 5 colours. The proof is by hand up to a finite computation, which the programs in this folder carry out in exact integers.

| $`k`$ | here | best lower bound by others found | by |
|---|---|---|---|
| 5 | **68** | 53 | Plasma AI [P] |
| 6 | **141** | 113 | [P] |
| 7 | **294** | 237 | [P] |
| 8 | **611** | 320 | Ivaj1 [I] |

The bounds of [P] are by hand and not peer reviewed; those of [I] are proved in Lean 4 (for $`k=5,6,7`$ they are 48, 89 and 168). For an upper bound, $`n(5)\le102`$ [HMT]. Earlier versions of this note had 65, 135, 280 and 581 (24 December 2026) and 68, 138, 287 and 596 (25 December 2026).

**What is known and what is new.** The method is known for Property B, that is, for one family of $`k`$-sets in place of two. That a point must be last in one set and first in another is Pluhár's idea [Pl]. Cherkashin and Kozik [CK] place the points at independent uniform times and integrate over the time of that point. Grill and Linzmayer [GL] take the least of several bounds at that point. Most of the tools used here are those of A. Ledesma Márquez [L] (18 December 2026), there for one family: the correlation inequality for the sets through one point, with a sum over the points and an inequality on pairs of sets that corresponds to Lemma 1; the choice of a random witness (Lemma 3); the splitting of a colour and the recursion that exposes one colour at a time (Sections 5 and 7); and the stars and the pairs of intersecting sets in Section 6 (Lemma 7, and Lemma 6 for $`g=2`$). The results of [L] are lower bounds for the least number $`m(k)`$ of sets in a $`k`$-uniform family without Property B, among them $`m(5)\ge37`$ and $`m(8)\ge300`$. As $`n(k)\ge m(k)`$, they are also bounds for $`n(k)`$, but smaller than those in the table. What I have not found elsewhere is the version of these tools for two families, with a degree on each side, and the resulting values for $`n(k)`$. The criterion of [P] is stated there for $`k\le7`$; evaluated for $`k=8`$ it gives about 495.

*Correction (24 December 2026).* Version 1 of this note did not mention [L], and wrongly said that two of the steps had not been found elsewhere.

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

Given that $`c`$ has time $`t`$, the set $`E`$ contains each other colour independently with probability $`t`$. The event that some $`e\setminus c`$ lies in $`E`$ is increasing in $`E`$, and the event that some $`f\setminus c`$ misses $`E`$ is decreasing. Call $`e\setminus c`$ for $`e\in L`$ with $`c\in e`$ the *left tails* and $`f\setminus c`$ the *right tails* at $`c`$. They are $`m`$-sets, where $`m=k-1`$, among the $`n=v-1`$ other colours, and those of one side are distinct. A left tail is *hit* if it lies in $`E`$, a right tail if it misses $`E`$. So $`B_c`$ is the event that a left tail and a right tail are hit. By Harris' inequality

```math
\Pr[B_c\mid t]\le\Pr[\text{a left tail is hit}\mid t]\cdot\Pr[\text{a right tail is hit}\mid t]. \tag{2}
```

Let $`s_c`$ be the number of pairs $`(e,f)\in L\times R`$ with $`e\cap f=\{c\}`$, that is, of disjoint pairs of a left and a right tail. For each of them both tails are hit with probability $`(t(1-t))^m`$, so

```math
\Pr[B_c]\le s_cW,\qquad W=\int_0^1(t(1-t))^{m}dt=\frac{(m!)^2}{(2m+1)!}. \tag{3}
```

Each pair $`(e,f)`$ is counted for at most one $`c`$. So $`\sum_cs_c\le|L||R|`$, and (1) and (3) give $`|L||R|\ge1/W`$, which is 630 for $`k=5`$.

## 3. The test

**Lemma 1.** $`\sum_c\bigl((k-2)s_c+l_cr_c\bigr)\le(k-1)|L||R|+|L\cap R|\le(k-1)|L||R|+\min(|L|,|R|)`$.

*Proof.* $`\sum_cl_cr_c`$ is the sum of $`|e\cap f|`$ over all pairs $`(e,f)\in L\times R`$. So a pair with $`|e\cap f|=i`$ contributes $`i`$ to the left side, and $`k-2`$ more if $`i=1`$. This is at most $`k-1`$ for $`i\le k-1`$. It is $`k`$ for $`i=k`$, that is, for $`e=f`$. ∎

Let $`\mathrm{cost}(l,r,s)`$ be an upper bound for $`\Pr[B_c]`$ for every colour with $`l_c=l`$, $`r_c=r`$ and $`s_c=s`$. Let $`p,\mu\ge0`$, and let $`\rho`$ be at least

```math
\mathrm{cost}(l,r,s)-p(l+r)-\mu\bigl((k-2)s+lr\bigr)
```

for all $`l,r`$ with $`l+r\le N`$ and $`m(l+r)\ge v-1`$ and all $`0\le s\le lr`$. As $`\sum_c(l_c+r_c)=k(|L|+|R|)\le kN`$, Lemma 1 gives

```math
\sum_c\Pr[B_c]\le v\rho+pkN+\mu\Bigl((k-1)\Bigl\lfloor\frac{N^2}4\Bigr\rfloor+\Bigl\lfloor\frac N2\Bigr\rfloor\Bigr). \tag{4}
```

(For $`x+y\le N`$ the largest value of $`(k-1)xy+\min(x,y)`$ is attained at $`x=\lfloor N/2\rfloor`$, $`y=\lceil N/2\rceil`$.) If the right side is less than 1, our jam cannot have $`v`$ colours. If $`l=0`$ or $`r=0`$, the cost is 0. Reversing the order exchanges the two sides, so $`l\le r`$ is enough. For $`k=5`$, $`N=67`$ also $`\min(|L|,|R|)\ge12`$ by the end of Section 2, so $`l,r\le55`$. The numbers $`p,\mu`$ for every case are in the certificate files.

*From times to the integral.* We have $`\Pr[B_c\mid t]=\sum_jb_j(t)h_j`$ with $`b_j(t)=\binom njt^j(1-t)^{n-j}`$, where $`h_j`$ is the probability of $`B_c`$ given $`|E|=j`$, and $`\Pr[B_c]=\frac1{n+1}\sum_{j=0}^nh_j`$. As $`0\le h_j\le1`$, for any times $`t_i`$ and weights $`y_i\ge0`$

```math
\Pr[B_c]\le\sum_iy_i\Pr[B_c\mid t_i]+\sum_{j=0}^n\max\Bigl(0,\frac1{n+1}-\sum_iy_ib_j(t_i)\Bigr). \tag{5}
```

The programs use rational times near the nodes of Gauss rules. Then the last sum is almost 0; it is computed exactly. So it remains to bound $`\Pr[B_c\mid t]`$ at given times.

## 4. Two hit tails

**Lemma 2 (one tail more or less).** Let $`V(l,r)`$ bound $`\Pr[B_c\mid t]`$ for all systems of $`l`$ left and $`r`$ right tails, where equal tails are allowed. Then $`V(l,r+1)`$ is also a bound for $`(l,r)`$, and so is $`\frac r{r-1}V(l,r-1)`$ if $`r\ge2`$. The same holds on the left.

*Proof.* For the first bound repeat a tail. For the second, name one hit right tail by a fixed rule whenever $`B_c`$ happens, and delete a uniformly chosen right tail. The named one survives with probability $`(r-1)/r`$. ∎

**Lemma 3 (random witness).** Let $`F,G`$ be nondecreasing concave functions on $`0,1,2,\dots`$ with $`F(0)=G(0)=0`$ such that, at time $`t`$, among any $`x`$ left tails on $`n-m`$ colours one is hit with probability at most $`F(x)`$, and among any $`x`$ right tails with probability at most $`G(x)`$. Let $`f_j=F(j)-F(j-1)`$ and $`g_j=G(j)-G(j-1)`$. If $`s_c\le s`$, then

```math
\Pr[B_c\mid t]\le\sum_{i=1}^{s}f_{\lceil i/r\rceil}\,g_{\lceil i/l\rceil}.
```

*Proof.* Let $`X,Y`$ be the numbers of hit left and right tails. If both are positive, choose a hit left tail and a hit right tail, uniformly and independently. They are disjoint. So with $`a=t^m`$, $`b=(1-t)^m`$ the probability is the sum of $`ab\,\mathrm E[1/(XY)\mid A,C\text{ hit}]`$ over the disjoint pairs $`(A,C)`$ of a left and a right tail. Given that $`A`$ and $`C`$ are hit, the other colours are still independent. In $`E`$, $`1/X`$ does not increase and $`1/Y`$ does not decrease. So by Harris' inequality the mean of the product is at most the product of the means. As $`A`$ and $`C`$ are disjoint,

```math
a\,\mathrm E[1/X\mid A,C\text{ hit}]=\Pr[A\text{ chosen}\mid C\text{ hit}]=:u_{AC},
```

```math
b\,\mathrm E[1/Y\mid A,C\text{ hit}]=\Pr[C\text{ chosen}\mid A\text{ hit}]=:w_{AC}.
```

Hence $`\Pr[B_c\mid t]\le\sum u_{AC}w_{AC}`$.

Fix $`C`$. For $`x`$ of the left tails disjoint from $`C`$, the sum of the $`u_{AC}`$ is at most the probability that one of them is hit, given that $`C`$ is hit. They lie among the $`n-m`$ colours outside $`C`$, so this is at most $`F(x)`$. In the same way any $`x`$ of the $`w_{AC}`$ with the same $`A`$ add up to at most $`G(x)`$.

Sort the numbers $`u_{AC}`$ into $`u'_1\ge u'_2\ge\dots`$ and the $`w_{AC}`$ into $`w'_1\ge w'_2\ge\dots`$. Then $`\sum u_{AC}w_{AC}\le\sum_iu'_iw'_i`$. The $`i`$ largest $`u`$ belong to at most $`r`$ tails $`C`$, say $`x_C`$ of them to $`C`$. Their sum is at most $`\sum_CF(x_C)`$. As $`F`$ is concave, this is largest if the $`x_C`$ are as equal as possible, so $`u'_1+\dots+u'_i\le U_1+\dots+U_i`$ with $`U_i=f_{\lceil i/r\rceil}`$. Likewise $`w'_1+\dots+w'_i\le W_1+\dots+W_i`$ with $`W_i=g_{\lceil i/l\rceil}`$. The sequences $`U_i,W_i`$ do not increase. By Abel summation, used twice, $`\sum u'_iw'_i\le\sum U_iw'_i\le\sum U_iW_i`$ over $`i\le s_c`$, and further terms only add. ∎

So bounds are needed for the probability that one of $`q`$ tails of one side is hit, among $`n`$ colours for (2) and among $`n-m`$ colours for Lemma 3. In Lemma 3 the programs take for $`F`$ and $`G`$ concave functions above the bounds computed. The increments are rounded up, and then each is replaced by the largest of itself and all later ones, so that they do not increase and their sums are still upper bounds.

## 5. The recursion for k = 5

A *link* is a multiset of left rows and one of right rows (sets of colours), and a flag for each side that says whether the side still needs a hit row. *Success* means that each side that needs one has a hit row. The tails at $`c`$ are a link with rows of length 4 on $`n`$ colours. If one side needs no row, we get the probability for the other side alone.

**Lemma 4 (splitting).** Divide the rows through a colour $`w`$ into two groups, and in the second group replace $`w`$ by a new colour $`w'`$, independent, with the same $`t`$. The probability of success does not fall.

*Proof.* Fix $`E`$ on all colours but $`w,w'`$. A side is *served* if it needs no row or if a row without $`w`$ is hit. If both sides are served, the probability is 1 before and after. If neither is, success needed $`w\in E`$ and $`w\notin E`$, so it was 0. Suppose that only the left side is served. If no right row through $`w`$ has all its other colours outside $`E`$, the probability was 0. Otherwise it was $`1-t`$, and that row still gives $`1-t`$ afterwards. The mirror case has $`t`$. ∎

Repeated splitting makes all rows disjoint. So with rows of lengths $`a_i`$ on the left and $`b_j`$ on the right

```math
\Pr[\text{success}]\le\Bigl(1-\prod_i(1-t^{a_i})\Bigr)\Bigl(1-\prod_j\bigl(1-(1-t)^{b_j}\bigr)\Bigr), \tag{6}
```

with the factor 1 for a side that needs no row.

*States.* A state consists of the numbers of rows of each side with 1, 2, 3 and 4 colours, the two flags, a number $`q`$, and a cap $`g\in\{2,3,4\}`$. A link *realises* it if it has these rows, at most $`q`$ colours, and, for $`g\lt4`$, no colour in more than $`g`$ rows. Rows of a side that needs none are dropped. Let $`S`$ be the sum of the lengths of the rows. The value $`V`$ of a state is computed as follows.

- (i) If a side needs a row and has none, $`V=0`$. If no side needs one, $`V=1`$. If $`g\lt4`$ and $`S\gt gq`$, no link realises the state.
- (ii) $`V`$ is never more than the right side of (6). If $`S\le q`$ or $`q=0`$, it is the right side of (6).
- (iii) Otherwise some colour lies in at least $`\lceil S/q\rceil\ge2`$ rows. Let $`j`$ be the lesser of 4 and the greatest number of rows through a colour. $`V`$ is the largest result for $`j`$ from $`\max(2,\min(4,\lceil S/q\rceil))`$ to $`g`$. A *pattern* says how many rows of each of the 8 types (side and length) a colour meets, $`j`$ in all. Its score is $`tV_1+(1-t)V_2`$. Here $`V_1`$ belongs to the state after the colour is put into $`E`$: the left rows met lose a colour (if one becomes empty, the left side needs no row any more) and the right rows met are dropped. $`V_2`$ is the mirror image. Patterns that lead to a state that no link realises are left out. For $`j\lt4`$ the two new states have $`q-1`$ colours and the cap $`j`$. For $`j=4`$ four occurrences of a colour are split off as a new colour (Lemma 4), and the new states have $`q`$ colours and no cap.
- (iv) For $`j\lt4`$ at least $`y=S-(j-1)q`$ colours lie in exactly $`j`$ rows. Take a set of row types whose rows have $`T`$ places in all; the program uses each single type, and all left types together. If $`y\gt0`$, one of these $`y`$ colours meets at most $`T/y`$ rows of the set, and one meets at most $`(S-T)/y`$ of the others. We may choose which colour to put into $`E`$ or not. So the result for $`j`$ is at most the largest score over the patterns that meet at most $`T/y`$ rows of the set, at most the largest over those that meet at most $`(S-T)/y`$ others, and at most the largest score of all. The least of these numbers is taken.

**Lemma 5.** $`V`$ is at least the probability of success of every link that realises the state.

*Proof.* By induction on $`S`$, for the reasons given in each step. Given whether the colour lies in $`E`$, the rest is a link that realises the new state. ∎

A link on fewer colours also realises the state. So a table for $`n`$ colours serves $`v=n+1`$ and $`v=n`$.

*The bound at time $`t`$ for $`k=5`$* is the least of the product (2), the recursion for both sides together, and Lemma 3 with $`s=s_c`$. In (2) and Lemma 3 the one-sided bounds come from the recursion with one side left out, for up to 55 tails. For pairs $`(l,r)`$ without a table of their own, the two-sided bound comes from Lemma 2.

## 6. Bounds for one side by hand, k = 6, 7 and 8

Let $`P_u=t^u`$. We bound the probability that none of $`q`$ left tails among $`n`$ colours is hit from below; for right tails put $`1-t`$ in place of $`t`$. In Lemma 3 the same is done with $`n-m`$ colours. All bounds use that the events that a tail is not hit are decreasing, so that the probability that they all happen is, by Harris' inequality, at least the product over groups of tails. The simplest bound is $`(1-P_m)^q`$.

*Overlaps.* The $`q`$ tails fill $`qm`$ places. So the sum of $`|a\cap a'|`$ over the pairs of tails is at least $`Q(qm)`$, where $`Q(x)`$ is the least value of $`\sum_i\binom{d_i}2`$ over integers $`d_1,\dots,d_n\ge0`$ with sum $`x`$. It is attained when the $`d_i`$ are as equal as possible.

**Lemma 6 (blocks).** Let $`2\le g\le4`$. Let

```math
b_g=1-gP_m+\tbinom g2P_{2m}-\tbinom g3P_{3m},
```

and let $`\lambda_g\ge0`$ be such that for any three different $`m`$-sets that are not pairwise disjoint, with pairwise intersections of sizes $`q_1,q_2,q_3`$ and a union of size $`u`$,

```math
\sum_{i=1}^3\bigl(P_{2m-q_i}-P_{2m}\bigr)-(g-2)\bigl(P_u-P_{3m}\bigr)\ge\lambda_g(q_1+q_2+q_3);
```

for $`g=2`$ let $`\lambda_2=P_{2m-1}-P_{2m}`$ instead. If the sizes of the pairwise intersections of $`g`$ different tails add up to $`\tau`$, then none of them is hit with probability at least $`b_g+\lambda_g\tau`$.

*Proof.* The probability is at least $`1-S_1+S_2-S_3`$, where $`S_i`$ is the sum of the probabilities that $`i`$ given tails are hit. Compare $`S_2`$ and $`S_3`$ with their values for disjoint tails. For $`g=2`$ the gain $`P_{2m-i}-P_{2m}`$ is convex in $`i`$ and so at least $`i\lambda_2`$. For $`g\ge3`$ divide the gain of each pair equally among the $`g-2`$ triples that contain it, and add up the inequality over the triples. Each pair is counted $`g-2`$ times on both sides. ∎

Let the sum of all $`|a\cap a'|`$ be at least $`T`$. Divide the $`q`$ tails at random into $`\lfloor q/g\rfloor`$ blocks of $`g`$ and one block of $`e=q-g\lfloor q/g\rfloor`$. In some division the intersections within the blocks add up to at least

```math
K=T\,\frac{\lfloor q/g\rfloor\binom g2+\binom e2}{\binom q2}.
```

If all $`b_i\gt0`$ and $`\lambda_i\ge0`$ for the block sizes used, none of the tails is hit with probability at least $`(1+K\min\lambda_i/b_i)\prod b_i`$. Here the product is over the blocks, the minimum is over the block sizes at least 2, and $`b_1=1-P_m`$. For $`T=Q(qm)`$ the number $`K`$ may be rounded up, since the sum is an integer.

**Lemma 7 (stars).** Let $`h\le\lceil qm/n\rceil`$, and let $`P(q-h)`$ be a lower bound for the probability that none of any $`q-h`$ tails is hit. Then $`\bigl((1-t)+t(1-t^{m-1})^h\bigr)P(q-h)`$ is one for $`q`$ tails.

*Proof.* Some colour lies in at least $`h`$ of the tails. For $`h`$ of these, none is hit if this colour is not in $`E`$; if it is, none is hit with probability at least $`(1-t^{m-1})^h`$ by Harris' inequality. Use Harris' inequality again for these $`h`$ tails and the others. ∎

The program takes the best of these bounds and those of Section 7, lowers the values so that they do not increase in $`q`$, and replaces them by the greatest convex function below them.

**Lemma 8 (the product for large s).** Let $`T_L,T_R`$ be the sums of $`|a\cap a'|`$ over the pairs of left tails and over the pairs of right tails at $`c`$. Then $`T_L\ge Q(lm)`$, $`T_R\ge Q(rm)`$ and

```math
T_L+T_R\ge Q((l+r)m)-m(lr-s_c).
```

*Proof.* Let a colour lie in $`x`$ left and $`y`$ right tails. Then $`\binom{x+y}2=\binom x2+\binom y2+xy`$. The sum of $`xy`$ over the colours is the sum of $`|a\cap a'|`$ over all pairs of a left and a right tail. It is at most $`m(lr-s_c)`$, since $`s_c`$ of the pairs are disjoint. ∎

Let $`s_c\ge s'`$, and let $`M_L(T)`$ and $`M_R(T)`$ be nonincreasing upper bounds for the two factors in (2) if $`T_L\ge T`$ and if $`T_R\ge T`$; they come from the blocks. Let $`x=Q(lm)`$, $`y=Q(rm)`$ and $`D=Q((l+r)m)-m(lr-s')-x-y`$. If $`D\gt0`$, take $`0=d_0\le\dots\le d_J=D`$ (the program has $`J=8`$ equal steps). Then

```math
\Pr[B_c\mid t]\le\max_{0\le j\lt J}M_L(x+d_j)\,M_R(y+D-d_{j+1}).
```

Indeed, if $`T_L\ge x+D`$, the term for $`j=J-1`$ is a bound. Otherwise $`x+d_j\le T_L\le x+d_{j+1}`$ for some $`j`$, and then $`T_R\ge y+D-d_{j+1}`$.

## 7. The recursion for one side, k = 6, 7 and 8

*States.* The recursion of Section 5 is used for the left tails alone; for the right tails put $`1-t`$ in place of $`t`$. A state consists of the numbers $`c_1,\dots,c_m`$ of rows with $`1,\dots,m`$ colours, a number $`q`$ of colours and a cap $`g\in\{2,\dots,G\}`$, where $`G\le7`$ is fixed and $`g=G`$ means no cap. Steps (i) to (iv) are the same with $`G`$ in place of 4, with the left side as the only one that needs a hit row, and with more sets in (iv): for every set $`D`$ of row lengths, whose rows have $`T`$ places in all, only the patterns count that meet at most $`T/y`$ rows with a length in $`D`$, and the least of the results is taken. (The program for $`k=7,8`$ uses only the sets $`D`$ of consecutive lengths, and also that a row has at most $`q`$ colours and that a colour lies in at most as many rows as there are.) The proof of Lemma 5 does not change. So $`V`$ gives an upper bound for the probability that one of $`q`$ tails on at most $`n`$ colours is hit. Below, $`N_w(x)`$ is a lower bound for the probability that none of any $`x`$ left tails on at most $`w`$ colours is hit, and $`N'_w(x)`$ the same for right tails.

The bounds of this section are combined with those of Section 6: the best one is taken, and Harris' inequality is used for two groups of tails if their number is beyond the table. In Lemma 3 at most $`l`$ of the $`u_{AC}`$ have the same $`C`$ and at most $`r`$ of the $`w_{AC}`$ have the same $`A`$. So $`F`$ has to be concave only on $`0,\dots,l`$ and $`G`$ only on $`0,\dots,r`$.

**Lemma 9 (nearly separate sides).** Let at most $`z`$ pairs of a left and a right tail meet, that is, $`lr-s_c\le z`$. Let $`a+b=z`$ with $`0\le a\lt l`$ and $`0\le b\lt r`$. Then

```math
\Pr[B_c\mid t]\le\max_{m\le w\le n-m}\bigl(1-N_w(l-a)N_n(a)\bigr)\bigl(1-N'_{n-w}(r-b)N'_n(b)\bigr).
```

*Proof.* Number the pairs that meet. Mark the left tail of each of the first $`a`$ pairs and the right tail of each of the others. Mark further tails until exactly $`a`$ left and $`b`$ right tails are marked. Every unmarked left tail is disjoint from every unmarked right tail. Let $`w`$ be the number of colours in the unmarked left tails. Then the unmarked right tails have at most $`n-w`$ colours, and $`m\le w\le n-m`$ since both kinds exist. By Harris' inequality no left tail is hit with probability at least $`N_w(l-a)N_n(a)`$, and the same on the right. Use (2). ∎

**Lemma 10 (Lemma 3 for nearly separate sides).** Let $`z,a,b`$ be as in Lemma 9 and let $`s_c\le s`$. For $`m\le w\le n-m`$ let $`F_w`$ be nondecreasing and concave on $`0,\dots,l`$ with $`F_w(0)=0`$ and

```math
F_w(x)\ge\min\Bigl(1-N_{n-m}(x),\ \max_{0\le e\le\min(a,x)}\bigl(1-N_{\min(w,n-m)}(x-e)\,N_{n-m}(e)\bigr)\Bigr),
```

and let $`G_w`$ on $`0,\dots,r`$ be the same for the right tails, with $`b`$ and $`n-w`$ in place of $`a`$ and $`w`$. Let $`f_{w,j}`$ and $`g_{w,j}`$ be their increments. Then

```math
\Pr[B_c\mid t]\le\max_{m\le w\le n-m}\ \sum_{i=1}^sf_{w,\lceil i/r\rceil}\,g_{w,\lceil i/l\rceil}.
```

*Proof.* Mark tails as in Lemma 9, and let $`w`$ be the number of colours of the unmarked left tails. Fix a right tail $`C`$. Among any $`x`$ left tails disjoint from $`C`$, some number $`e\le\min(a,x)`$ are marked. The other $`x-e`$ lie on at most $`w`$ colours, and all $`x`$ lie on the $`n-m`$ colours outside $`C`$. So, given that $`C`$ is hit, one of the $`x`$ is hit with probability at most $`F_w(x)`$. The same holds with the sides exchanged, and the rest of the proof of Lemma 3 applies. ∎

For $`k=7`$ and $`8`$ the tables are kept small as follows. Give a row with $`i`$ colours the weight $`2^{m-i}`$, and keep only the states with at most $`A`$ rows and total weight at most $`B`$, for fixed $`A\le B`$.

**Lemma 11 (fewer states).** Whenever the recursion needs the value of a state that is not kept, take away rows, the shortest first, until a state is reached that is kept. Let $`V'`$ be its value and $`i_1,i_2,\dots`$ the lengths of the rows taken away. Then the recursion with $`1-(1-V')\prod_j(1-t^{i_j})`$ in place of the missing value still gives upper bounds.

*Proof.* Take a system of rows that realises the state. Without the rows taken away it realises the state that is kept, since the number of colours and the cap still hold. By Harris' inequality none of the rows is hit with probability at least $`(1-V')\prod_j(1-t^{i_j})`$. The state that is kept is no larger, so the induction on $`S`$ goes through. ∎

*A gain for each splitting.* The remaining two lemmas are used only for $`k=6`$, so $`m=5`$, for $`q`$ from 8 to 18 tails on 22 to 41 colours. Let $`q`$ different $`m`$-sets be given on at most $`n`$ colours. Let $`d_x`$ be the number of them that contain the colour $`x`$, and let

```math
\kappa=\sum_x\max(0,d_x-1)\ge mq-n,\qquad e=\sum_x\max(0,d_x-2).
```

Splitting one of the sets off a colour $`w`$ with $`d_w\ge2`$, as in Lemma 4, lowers $`\kappa`$ by 1. It lowers $`e`$ by 1 if $`d_w\ge3`$, and otherwise leaves it. The sets stay different. After $`\kappa`$ splittings they are disjoint, and then one of them is hit with probability $`1-(1-t^m)^q`$.

**Lemma 12 (gain).** Let $`j\ne h`$ be two of the sets, both through $`w`$, and let $`i=|j\cap h|`$. If $`j`$ is split off $`w`$, the probability that one of the sets is hit rises by at least

```math
t(1-t)\,t^{2m-1-i}\prod_{g}\bigl(1-t^{m-i_g}\bigr),\qquad i_g=|g\cap(j\cup h)|,
```

where $`g`$ runs over the sets that do not contain $`w`$. Moreover $`\sum_gi_g\le2m-2i+e`$, even if $`g`$ runs over all the sets other than $`j,h`$.

*Proof.* Consider the colours other than $`w`$ and the new one. If no set without $`w`$ is hit and $`(j\cup h)\setminus w`$ lies in $`E`$, the probability rises from $`t`$ to $`1-(1-t)^2`$, that is, by $`t(1-t)`$. In all other cases it does not fall (Lemma 4). The set $`(j\cup h)\setminus w`$ has $`2m-1-i`$ colours. Given that it lies in $`E`$, a set $`g`$ without $`w`$ is hit with probability $`t^{m-i_g}`$, and Harris' inequality gives the product. For the last claim, a colour $`x`$ in exactly one of $`j,h`$ lies in $`d_x-1\le1+\max(0,d_x-2)`$ other sets, and a colour in both lies in $`d_x-2`$ others. ∎

Let $`i^*`$ be the size of the largest intersection of two of the sets at some moment. As the sets are different, $`i^*\le4`$. As long as $`\kappa\ge1`$, also $`i^*\ge1`$, and there are two ways to choose the next splitting.

- *First way.* Take $`j,h`$ with $`|j\cap h|=i^*`$. Then $`i_g\le2i^*`$ for all $`g`$, since $`g`$ meets each of $`j,h`$ in at most $`i^*`$ colours.
  - Let $`i^*\ge3`$. If $`e\ge2i^*`$, count the gain as 0. If $`e\lt2i^*`$, then $`\sum i_g\lt10`$, so at most one $`g`$ has $`i_g=5`$. As at most $`4`$ colours lie in exactly one of $`j,h`$, this $`g`$ contains a colour of $`j\cap h`$. Take that colour as $`w`$, so that $`g`$ is not in the product. So $`i_g\le4`$ may be used.
  - Let $`i^*=1`$ and $`e=0`$. Then the sets are the vertices of a simple graph whose edges are the $`\kappa`$ colours with $`d_x=2`$, with degrees at most 5. Take for $`j,h`$ an edge with the least sum $`\sigma`$ of the two degrees. Then $`\sum i_g\le\sigma-2`$. Let $`a`$ be the greatest degree, so $`2a\ge\sigma`$. If $`a\lt\sigma`$, the $`a`$ neighbours of a vertex of degree $`a`$ have degrees at least $`\sigma-a`$, so $`2\kappa\ge a+a(\sigma-a)`$. If $`a\ge\sigma`$, then $`\kappa\ge a`$, and the inequality holds with $`\sigma-1`$ in place of $`a`$. So $`2\kappa`$ is at least the least value of $`a+a(\sigma-a)`$ over $`\sigma/2\le a\lt\sigma`$, $`a\le5`$, which bounds $`\sigma`$.
  - In the other cases use $`i_g\le2i^*`$ and $`\sum i_g\le2m-2i^*+e`$.
- *Second way*, if $`e\ge1`$. Take $`w`$ with $`d_w\ge3`$ and two sets $`j,h`$ through $`w`$, so that $`e`$ falls for certain. If $`i^*\le2`$, then $`1\le|j\cap h|\le i^*`$ and $`i_g\le2i^*`$; the least gain over the possible values of $`|j\cap h|`$ is counted. If $`i^*\ge3`$, count the gain as 0.

In each case let the product in Lemma 12 be replaced by its least value under these conditions on the $`i_g`$; it has at most $`q-2`$ factors. Let $`\Gamma(0,e)=0`$, and let $`\Gamma(\kappa,e)`$ be the minimum over $`i^*=1,\dots,4`$ of the larger of two numbers: the gain of the first way plus $`\min(\Gamma(\kappa-1,e),\Gamma(\kappa-1,e-1))`$, and the gain of the second way plus $`\Gamma(\kappa-1,e-1)`$. (Without the terms with $`e-1`$ if $`e=0`$.) By induction on $`\kappa`$ one of the sets is hit with probability at most $`1-(1-t^m)^q-\Gamma(\kappa,e)`$.

If $`e`$ is large, the sets overlap a lot. As $`\binom d2\ge\max(0,d-1)+\max(0,d-2)`$, we have $`\sum_x\binom{d_x}2\ge\kappa+e\ge mq-n+e`$. Let $`R(\tau)`$ be an upper bound for the probability that one of the sets is hit if $`\sum_x\binom{d_x}2\ge\tau`$. Then this probability is at most the larger of $`R(mq-n+24)`$ and

```math
\max_{0\le e\lt24}\ \min\Bigl(1-(1-t^m)^q-\min_{mq-n\le\kappa\le mq}\Gamma(\kappa,e),\ \ R\bigl(mq-n+3\lfloor e/3\rfloor\bigr)\Bigr).
```

This also serves for fewer than $`q`$ tails, since more tails can be added: there are $`\binom n5\ge24`$ sets to choose from, and the program uses at most 24 tails here.

**Lemma 13 (recursion with a demand).** $`R(\tau)`$ can be computed by the recursion of this section, if a state also has a number $`\tau`$, a system realises it only if $`\sum_x\binom{d_x}2\ge\tau`$, and the following changes are made. Let $`\varrho`$ be the number of rows.

- If the greatest possible degree is $`g'`$ (the lesser of the cap $`g`$ and $`\varrho`$, or $`\varrho`$ without a cap), no system realises a state with $`\tau\gt\lfloor S/g'\rfloor\binom{g'}2+\binom{S\bmod g'}2`$.
- Let the colour met have degree $`j\lt G`$, the greatest degree. If it is put into $`E`$, $`\tau`$ falls by $`\binom j2`$. If not, $`\tau`$ falls by $`\binom j2`$ and by $`(i-1)(j-1)`$ more for each row met with $`i`$ colours.
- For $`j=G`$ put $`\binom G2+G(\varrho-G)`$ in place of $`\binom j2`$ and $`\varrho-1`$ in place of $`j-1`$.
- In (ii), $`S\le q`$ gives the product only if $`\tau\le0`$. Otherwise go on with (iii); some colour then has degree at least 2.
- In (iv) also $`y\ge(2\tau-S(j-2))/j`$.

*Proof.* The first bound is the largest value of the convex sum for degrees at most $`g'`$ with sum $`S`$. If the colour is put into $`E`$, the other degrees do not change. If not, the rows met disappear, and each of their other places lowers a degree $`d\le j`$ by 1 and so $`\binom d2`$ by at most $`j-1`$. For $`j=G`$ a colour of degree $`d`$ keeps $`d-G`$ places, and $`\binom d2-\binom{d-G}2=\binom G2+G(d-G)`$ with $`d\le\varrho`$. For the last claim, let $`y'`$ colours have degree $`j`$. The others have degree at most $`j-1`$, so $`\binom d2\le d(j-2)/2`$ for them, and $`\tau\le y'\binom j2+(S-jy')(j-2)/2=(jy'+S(j-2))/2`$. ∎

*The bound at time $`t`$ for $`k=6,7,8`$* is the least of the product (2), improved by Lemma 8, and Lemmas 3, 9 and 10. Lemmas 3 and 10 assume only $`s_c\le s`$, and Lemmas 8, 9 and 10 only a lower bound for $`s_c`$. For a block $`s'\le s\le s''`$ the program uses $`s''`$ in Lemma 3, $`s'`$ in Lemma 8, $`z=lr-s'`$ in Lemma 9, and $`z=lr-s'`$ with $`s''`$ in Lemma 10. This is valid in the whole block. The blocks have length 64, 8 and at last 1. For $`k=5`$ the same blocks are used, with Lemma 3 at $`s''`$.

## 8. Result

In all cases left open by (b), (c) and (d) the right side of (4) is less than 1.

| $`k`$ | $`N`$ | open cases | largest value | at $`v`$ |
|---|---|---|---|---|
| 5 | 67 | $`19\le v\le37`$ | 0.99942 | 25 |
| 6 | 140 | $`25\le v\le64`$ | 0.99621 | 36 |
| 7 | 293 | $`33\le v\le109`$ | 0.99869 | 58 |
| 8 | 610 | $`41\le v\le183`$ | 0.99918 | 77 |

So $`n(5)\ge68`$, $`n(6)\ge141`$, $`n(7)\ge294`$ and $`n(8)\ge611`$. ∎

## 9. The programs

| command | proves | time |
|---|---|---|
| `python3 k5/check.py k5/cert67.json 2` | $`n(5)\ge68`$ | about 26 minutes |
| `python3 k6/check.py k6/cert_k6.json 4` | $`n(6)\ge141`$ | about 6 minutes |
| `python3 k78/check.py k78/cert_k7.json 4` | $`n(7)\ge294`$ | about 11 minutes |
| `python3 k78/check.py k78/cert_k8.json 4` | $`n(8)\ge611`$ | about 20 minutes |

They need Python 3.9 or later with numpy, gcc, and for $`k=5`$ about 5 GB of memory. The last number is the number of processes. The last line must be `PROVED: n(5) >= 68` and so on. The programs find the cases themselves and recompute every bound, in integers, with every rounding in the safe direction. From the certificate files they take only times, weights, the numbers $`p,\mu`$, a starting value for $`\rho`$ that cannot make the result too small, the block sizes $`g`$ to try, the times and sizes of the tables for the recursion, for $`k=6`$ the numbers of colours for which Lemma 12 is used, and for $`k=5`$ the pairs $`(l,r)`$ for which the two-sided recursion is run. The recursions are [k5/linkrec.c](k5/linkrec.c), [k6/onerec.c](k6/onerec.c), [k6/ovrec.c](k6/ovrec.c) (Lemma 13) and [k78/dom.c](k78/dom.c). `python3 k5/test.py` compares the bounds for $`k=5`$ with exact enumeration for random small systems of tails.

They skip pairs $`(l,r)`$ and values of $`s`$ for which (3), the product (2) or, for $`k=5`$, the two-sided recursion already shows that the difference in Section 3 is at most $`\rho`$.

## 10. Status

Computer-assisted. Not peer reviewed, and no human expert has read it yet. Not formalised in Lean. Second programs (not included here), written separately but using the times, weights and numbers $`p,\mu`$ of the certificate files, reproduced the values in floating point to within 0.000002: for $`k=5`$ and $`7`$ for every open $`v`$, for $`k=6`$ and $`8`$ for 14 values of $`v`$ each, among them the largest. For $`k=7`$ and $`8`$ they took the tables of the recursion from the programs here and recomputed samples of these separately. The bounds for $`\Pr[B_c]`$ were also compared with exact enumeration in more than a thousand small cases.

## References

- [CK] D. Cherkashin, J. Kozik, *A note on random greedy coloring of uniform hypergraphs*, Random Structures & Algorithms 47 (2015), arXiv:1310.1368.
- [GL] K. Grill, D. Linzmayer, *Improved Lower Bounds for Property B*, arXiv:2403.05674.
- [HMT] D. Hanson, G. MacGillivray, B. Toft, *Choosability of bipartite graphs*, Ars Combinatoria 44 (1996), 183–192.
- [I] Ivaj1, *erdos-629-lower-bounds*, [github.com/Ivaj1/erdos-629-lower-bounds](https://github.com/Ivaj1/erdos-629-lower-bounds) (December 2026).
- [L] A. Ledesma Márquez, *Improved Lower Bounds for Property B at Small Uniformities and Local Obstructions around the Abbott–Hanson Hypergraph*, [doi:10.5281/zenodo.25378480](https://doi.org/10.5281/zenodo.25378480) (18 December 2026), with Lean 4 proofs at [github.com/AbrahamCete/erdos-901-lean](https://github.com/AbrahamCete/erdos-901-lean).
- [P] Plasma AI, *Erdős wiki*, lemma L277, [github.com/plasma-ai/erdos](https://github.com/plasma-ai/erdos) (November 2026).
- [Pl] A. Pluhár, *Greedy colorings of uniform hypergraphs*, Random Structures & Algorithms 35 (2009).
