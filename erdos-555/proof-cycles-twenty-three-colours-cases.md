# Twenty-three and twenty-four colours: the cases

This is the second part of the proof of the following theorem. The first part is the page [Twenty-three and twenty-four colours](proof-cycles-twenty-three-colours.md).

**Theorem.** Let *k* be 23 or 24. As n and m tend to infinity,

$$R_k(C_{2n}) = 2(k-1)n + o(n), \qquad R_k(P_m) = (k-1)m + o(m).$$

The proof depends on the text [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths) by C. Qiao, Z. Lu and Q. Ying, posted on 22 December 2026, called QLY. That text is not peer reviewed, and the theorem depends on it: an error in one of the results quoted from it would break the proof. What is quoted, what is new and all definitions are in the first part. P20 is the page [Twenty colours](proof-cycles-twenty-colours.md). P21 is the page [Twenty-one and twenty-two colours](proof-cycles-twenty-one-colours.md) with its second part [the cases](proof-cycles-twenty-one-colours-cases.md). Formulas (1) to (43) and Lemmas T, P, H and 1 to 8 are those of P21. Formulas (44) to (60), Lemmas D, 9 and 10 and Lemma T without anchors are in Sections 1 to 6 of the first part.

Worked out with the help of an AI assistant. No human expert has read this proof.

We assume that a strict model for $q + 1$ colours exists, where *q* is 22 or 23, and choose it as in (B). Recall that *r* is the number of anchors, $f = q + 1 - r$ the number of free colours and $n_0 = q + f - 1$. For each *f* from 0 to $q + 1$ we derive a contradiction. Each test below is an inequality between numbers that the program computes; its margin is the left side minus the right side. All statements hold for both values of *q*.

**Different values of *τ* in one row.** For some *f* the program uses two or three values of *τ*. This is allowed, because the cases we distinguish do not depend on *τ*. The numbers of active, inactive and empty colours, the external pairs, the groups, the indices, the bare doubles, the masses $D_0$, *O*, *T* and the kind of the block that a label belongs to are determined by the model. Merging small pure blocks, whose threshold depends on *τ*, changes none of them: an atom is in one block of each colour, so it keeps the number of its Q roles. So for each case we may choose *τ* freely. The only exception is the division into residual and selected blocks for *f* = 2; there both subcases are tested with the same *τ*.

For a payment with one fixed value of *p* we use the notation of P21: $\Pi(M_0, s')$ is the maximum of 0 and of all numbers $\mu_pM_0 - \tfrac p2s^{\prime}$ with $\mu_p > 0$, over the 40 values of *p* named in Section 6.

## 7. At most two free colours

This section follows P21, Section 8, and through it QLY 23.4 and P20, Section 7. New is only that the mass *O* is treated by cases in the last part of *f* = 2, as in Section 6.2.

**f = 0** (QLY 23.4). By (D) every nonanchor has at least three centres. Then (25) is false if $B(0) + (q - 1)h > 0$.

**f = 1** (QLY 23.4, except for the payment). Here $n_0 = q$. By P21, Section 8, there is at most one group, and the two tests are

$$B(1) + (q - 1)\gamma > p_1, \qquad B(1) + \nu_3(p) + (q - 4)\mu_p > 0 \text{ for some } p,$$

the first if there is an ordinary atom and the second if there is none. Here $\nu_3(p)$ is the minimum of 2 and of all $\tilde G_x - mp/2$ with *m* ≥ 3. The argument uses *q* only through $n_0 = q$ and the fact that a colour has at most $q - 1$ centre blocks, of which at most 3 are bad. The term in *δ* that it drops is covered because (34) contains $15\delta$.

**f = 2.** Here $r = q - 1$ and $n_0 = q + 1$. Call the free colours *g* and *i*. The following cases and the statements on masses in them are those of P21, Section 8, where *q* occurs only through $n_0$.

*No ordinary atom.* (25) is false if $B(2) > 0$.

*Both colours represented* (QLY 23.4). Here $X + D_0 \le 4$, and (26) is false if $B(2) + (n_0 - 4)\gamma > 2(p_1 + v)$.

*Only colour i represented, one group.* The test is $B(2) + \Pi(n_0 - 5, 1) > p_1$.

*Only colour i represented, several groups.* Let *E* be the common label of the ordinary atoms, in colour *g*. Every bare double is centred in *g*, and there is at most one representative.

(a) *E* is a centre block. Let $p_0$ and $v_0$ be the numbers corresponding to $p_1$ and *v* if (H3) is used for *j* ≤ 2. For an integer *T* ≥ 9 the two cases $D_0 \le T$ and $D_0 > T$ are excluded by

$$B(2) + (n_0 - 2 - T)\gamma > p_1 + v, \qquad B(2) + \Pi\bigl(n_0 - 2 - \beta_g(T+1), 0\bigr) > 2v_0 + M(p_0 - v_0) .$$

The program takes the best *T*.

(b) *E* is a pure block. If *E* is residual, the ordinary atoms have mass less than *z*, and the test is

$$B(2) + \Pi(n_0 - 4, 0) > z\max_j \psi_j .$$

Let *E* be selected. As in P21 let $\psi_j^{\prime}$ be the maximum of $-2$ and of all $-\tilde G_x$ over the index choices for ordinary atoms of index *j* with $k' - b' - e' \ge 1$. These are cost bounds for the ordinary atoms, because each of them uses the selected pure block *E*. P21, Section 8, proves the following three facts. No block is excluded, so if colour *g* has at most *b* bad blocks, then $u(\mathcal R') + O \ge n_0 - X - b - \delta$ with the mass *X* ≤ 2 of the ordinary atoms. Next,

$$O \ge 2 - \tfrac12\sum (3 - j_x)u_x - \delta, \qquad (61)$$

the sum over ordinary *x*. Finally a representative of mass *x* saves $((x - \tau)^{+})^2$.

Let *o* be the integer with $o \le O < o + 1$. As in (25), with $\gamma O$ in place of $hZ$, the case is impossible if

$$B(2) + \gamma o > p_1 + v . \qquad (62)$$

On the other hand (35) gives $D_0 > n_0 - \delta - 2 - O > n_0 - 5 - o$, as $\delta < 2$. All bare doubles are centred in *g*, so this colour has at least $n_0 - 4 - o$ centre blocks, and we may take $b = \beta_g((n_0 - 4 - o)^{+})$. By Lemma 8

$$B(2) + 15\delta + \mu_p(u(\mathcal R') + O) + (\nu(p) - \mu_p)O < \sum u_x\psi_{j_x}' - \bigl((x_0 - \tau)^{+}\bigr)^2 ,$$

where $x_0$ is the mass of the representative, or 0. For the last term on the left we use either $O \ge o$ or (61). So let (*y*, *y′*) be the pair $(0, (\nu(p) - \mu_p)o)$ or the pair $(\nu(p) - \mu_p, 2(\nu(p) - \mu_p))$. The terms in *δ* that appear are covered by $15\delta$. Then

$$B(2) + (n_0 - b)\mu_p + y' < \sum u_x\bigl(\psi_{j_x}' + \mu_p + \tfrac12(3 - j_x)y\bigr) - \bigl((x_0 - \tau)^{+}\bigr)^2 .$$

As $X \le 2$, the right side is at most $2W + M(\psi_1' + \mu_p + y - W)$, where *W* is the maximum of 0 and of the numbers $\psi_j' + \mu_p + \tfrac12(3-j)y$ for *j* ≥ 2. So the case is impossible if for every integer *o* ≥ 0 either (62) holds or for some *p* and one of the two pairs

$$B(2) + (n_0 - b)\mu_p + y' > 2W + M(\psi_1' + \mu_p + y - W) . \qquad (63)$$

The program checks this for $o \le n_0$. For larger *o* the number *b* is the same as for $o = n_0$, and the left sides do not decrease.

## 8. Three free colours

The cases are those of P21, Section 9.1, which follow QLY 24.3 and P20, Section 8. The prices are those of Section 4 and the payments those of Section 6. Here $n_0 = q + 2$ and *L* = 3; the program checks the latter.

*All three colours represented.* As in P21, $X + D_0 \le 3L + 3 = 12$. So (26) is false if $B(3) + (n_0 - 12)\gamma > 3\max(P, U)$.

*Two or three empty colours.* (25) is false if $B(3) > \max(P, U)$.

*Exactly one empty colour g, and the other two form an external pair.* This is (60) with *f* = 3.

From now on there is exactly one empty colour *g*, and the other two, *i* and *i′*, are not an external pair. For the excluded blocks and the units of payment of P21, Section 7, formula (57) holds with

$$U_0 = n_0 - \sum (g_i + k_i) - 2s', \qquad K_0 = n_0 - 1 - s' - \sum g_i,$$

the sums over the colours with $g_i \ge 2$ groups, where $k_i = 2$ if $g_i = 2$ and $k_i = 1$ otherwise. This is how (37) was obtained. Let $\Gamma_1(g_i, \dots; s')$ be the number $\Gamma(U_0, K_0; \chi)^{+}$ with $\chi(p) = \tfrac p2s^{\prime}$ for the given numbers of groups.

*Both other colours have one group.* The test is $B(3) + \Gamma_1(s' = 2) > 2p_1$.

*One has one group, the other several.* The test, for $g_i = 2$ and $g_i = 3$, is

$$B(3) + \Gamma_1(g_i; s' = 1) > p_1 + \max(P, U) .$$

*Both have several groups.* Let $\Gamma_2$ be the smallest of the numbers $\Gamma_1(g_i, g_{i'}; s' = 0)$ for the pairs (2, 2), (2, 3) and (3, 3). Here we use deletion. A colour is multiple if it is active and a counted atom is centred there outside the main block. If one of the two colours is not multiple, the test is

$$B(3) + \Gamma_2 > \max(P, U) + \max(p_1, U) .$$

Let both be multiple. Write $i \to i^{\prime}$ if a representative of *i* has its label in colour *i′*. If $i \to i^{\prime}$ or $i' \to i$, the two colours cost at most $p_1 + 3v + (p_1 - 2v)^{+}$ by the argument in P20, Section 8, for three free colours, in which the number of colours does not occur. The test is

$$B(3) + \Gamma_2 > p_1 + 3v + (p_1 - 2v)^{+} .$$

*Both multiple and no edge.* This case is taken from P21, Section 9.1, without change; *q* occurs there only through $n_0$. For an integer *T* ≥ 11 the cases $D_0 \le T$ and $D_0 > T$ are excluded by

$$B(3) + (n_0 - 6 - T)\gamma > 2P, \qquad B(3) + \Pi\bigl(n_0 - 7 - \beta_g(T - 1), 0\bigr) > 2\bigl(v + v_0 + M(p_0 - v)\bigr) .$$

The program takes the best *T*.

## 9. Four up to q − 3 free colours

The following cases exhaust all possibilities. The division is that of QLY 24.1, 24.3 and 24.4.

1. *Two or more colours are empty.* Then (25) is false if $B(f) > (f - 2)\max(P, U)$.
2. *Exactly one colour is empty and two of the others form an external pair.* For *f* ≤ 9 the test is (60). For *f* ≥ 10 there is no payment, and the test is

$$B(f) > (f - 3)\max(P, U) + \max(A, A_1, 2U) .$$

3. *Exactly one colour is empty and there is no external pair.* For *f* ≤ 9 the test is (59) for all numbers of groups. For *f* ≥ 10 it is

$$B(f) > (f - 1)\max\bigl(p_1, \max_{g \ge 2}\max(\pi(g), \pi'(g))\bigr),$$

since a colour with one group costs at most $p_1$.

4. *No colour is empty.* Let *d* be the number of active colours, $0 \le d \le f$. The test is (31), that is $B(f) > dP + (f - d)U$. For each listed *τ* at which its margin is not larger than 1/10, and if at most 7 colours are inactive, the program also uses Lemma 9 with the multipliers $(\lambda, \kappa, \eta)$ listed for this *τ* in Section 13. It takes the best result over all *τ*.

In Lemma 9 the program lists for every inactive colour all lists of Lemma 4 and all $m_k$. It drops a choice if another one has a value $K_k$ at least as large, a number $m_k$ at most as large, and two groups if the first one has two groups; this does not change the maximum in (55). For each choice for the *s* inactive colours the maximum over the partitions of *d* is found step by step: if $w_c$ is the largest value of one class with *c* colours, then the best value for *n* colours is the maximum over *c* of $w_c$ plus the best value for $n - c$ colours.

## 10. Two or three anchors

This covers $f = q - 1$ and $f = q - 2$. We use (39) of P21, Section 10, with one change in the number *ϑ*. That section holds for $1 \le r \le 3$ and for every *q* with $3(q - 2) > 2q + 2$. We recall the notation. Fix an integer $\lambda_0$ with $-1 \le \lambda_0 \le r - 1$. An ordinary atom of index *j* has $q - j$ leaf roles, and it is called low if $j < q - \lambda_0$ and high otherwise. Let

$$\hat v = \max_{2 \le j < q - \lambda_0} \psi_j, \qquad \hat w = \max_{3 \le j < q - \lambda_0} \psi_j, \qquad v_{\ast} = \max_{j \ge 2} \psi_j ,$$

and $0 \le \rho \le \hat v - \hat w$. The loss of an atom is $\hat v$ minus its cost. For an active colour *i* let $a_i$ be the mass and $n_i$ the number of its representatives and $Y_i$ the mass of its counted outside atoms. What is needed from *ϑ* is only the following: if all counted outside atoms of *i* are low, then the loss in colour *i*, that is, of the main block and of these atoms, is at least $\rho Y_i - \vartheta$.

**The new number.** This holds with the maximum *ϑ* of 0 and of the two numbers

$$\max_{0 \le u \le 1}\bigl(\rho u - \tfrac12((2u - \tau_2)^{+})^2\bigr), \qquad \max_{0 \le L \le 1}\bigl(\rho L - ((L - \tau_2)^{+})^2\bigr) - (p_1 - v_{\ast}) + M(p_1 - v_{\ast}) . \qquad (64)$$

*Proof.* A low atom with *j* ≥ 3 has loss at least $\hat v - \hat w \ge \rho$. The loss of the main block is at least $(p_1 - v_{\ast})(1 - a_i) \ge 0$, and for $n_i = 1$ it is larger by $((a_i - \tau)^{+})^2$; this is shown in P21. If $n_i \ge 3$, every outside atom has *j* ≥ 3 and the loss is at least $\rho Y_i$. If $n_i = 2$, at most one outside atom has *j* = 2, since its labels are the two labels of the representatives. Let *u* be its mass. By (T1) its number $h^{+}$ is at least $2u$, so it saves $\phi_2(2u)$ per unit, and the loss is at least $\rho Y_i$ minus the first number in (64) or minus 0.

Let $n_i = 1$. We claim that at most one outside group contains atoms with *j* = 2. By (1) the block $M_i$ has mass more than $q - 1$ and the centre block of an atom with *j* = 2 mass more than $q - 2$. Two such blocks besides $M_i$ would give mass more than $3q - 5 > 2q + 2$. Let *L* be the mass of this group and $Y' \le L$ the mass of its atoms with *j* = 2. By (D1) they have loss at least $\phi_2(L)$ per unit. So the outside atoms have loss at least $\rho Y_i - Y'(\rho - \phi_2(L))^{+}$, and the term subtracted is at most the maximum of $\rho L - ((L - \tau_2)^{+})^2$ over *L*, which is at least 0. The loss of the main block is at least

$$(p_1 - v_{\ast})(1 - a_i) + ((a_i - \tau)^{+})^2 \ge (p_1 - v_{\ast}) - M(p_1 - v_{\ast}) .$$

Together this is the second number in (64). ∎

With this *ϑ* and with

$$\Delta = \sum_{i=0}^{\lambda_0} (N_i - N_{i+1})\bigl(4 + 4i + (f - d)\lfloor r/(r - i) \rfloor\bigr),$$

where $N_i$ is the largest of $\hat v - \rho$ and $\psi_{q-i}, \psi_{q-i-1}, \dots, \psi_{q-\lambda_0}$ for $0 \le i \le \lambda_0$ and $N_{\lambda_0+1} = \hat v - \rho$, the model is impossible if for some $\lambda_0$ and *ρ*

$$B(f) - \hat vn_0 - (p_1 - \hat v)d - (a_0 - \hat v)^{+}T + \rho(q - 1 - f + d - T) - \vartheta d - \Delta > 0 . \qquad (39)$$

Here *T* is the mass of the atoms without centre that are not users, so *T* = 0 for *r* ≥ 2. The program finds (39) for $f = q - 2$ and $f = q - 1$ with *T* = 0 for every $d = 0, \dots, f$. It tries all $\lambda_0$ and the 17 values $\rho = a(\hat v - \hat w)/16$.

## 11. One anchor

This section follows QLY 21.2 and Section 11 through P21, Section 11. Changed is only that *T* is shown to be larger than 4 instead of 3, which removes the representatives from the last step.

Now $f = q$, $n_0 = 2q - 1$, and *δ* < 1, *ξ* ≤ 2 by (T5). Let $\mathcal T$ be the set of the atoms without centre that are not users, *T* its mass, and *A* the mass of all representatives, so $A \le f$. Let $a_0$ be the maximum of 0 and of $-\tilde G_x$ over the index choices with *m* = 0 and $k' + l \ge q$. As in P21, (39) may be used with the value *ϑ* of Section 10, since the coefficients of *δ* and *ξ* in (22), after paying the users, are at least $q - 9$, and the program checks $q - 9 > 2v$. It also checks $a_0 > v$.

**T is larger than 4.** The bound (40), $(T - .344)A \le T^2 + 2T$, holds for every *T* > .344.

- *T* ≤ 3/5. The left side of (39) decreases in *T*. The program finds it positive at $T = 3/5$ for each $d = 0, \dots, f$.
- 3/5 ≤ *T* ≤ 4. With *ρ* = 0 and without any loss it is enough that

$$B(f) - vn_0 - (p_1 - v)A - (a_0 - v)T > 0 . \qquad (41)$$

  Let $g(T) = (T^2 + 2T)/(T - .344)$, so $A \le g(T)$. This function is $T + 2.344 + .806336/(T - .344)$, so it is convex. The program checks that it decreases up to 6/5 and that $g(6/5) < 6$ and $g(4) < 6.6$. Divide the interval from 3/5 to 6/5 into 12 equal parts. On each part the program finds (41) with $\min(f, g)$ at the left end in place of *A* and with the right end in place of *T*. For $6/5 \le T \le 4$ it finds (41) with 6.6 in place of *A* and 4 in place of *T*.

So *T* > 4.

**There is no representative.** An atom of $\mathcal T$ has its only leaf role in the anchor block. So it meets a representative of mass *x* as a Q in the centre block of the representative, where Qs have mass at most $2 - 2x$, or at its label, where the other Qs have mass at most $2 - x$. So $T \le 4 - 3x < 4$, which is false.

**The scores** (QLY 21.2). Use (4) with $b = 3/20$. The left side is positive. The terms on the right are called scores; the terms $-u_xe_x$ are dropped. The program checks $2/q \le b \le 1$ and $2b(q-1) > 1$. As in P21 the scores are bounded as follows.

- The anchor has score $(1 + 2b)u - 2b \le 1$.
- An atom of $\mathcal T$ has $j = q - 1$ and $u_x \le 1/(q-1)$ by (2). Its score per unit mass $2 + qb - (q-1)u - 2b/u$ increases up to $u = 1/(q-1)$, where it is $1 - (q-2)b < 0$. So $\mathcal T$ has total score at most $-((q-2)b - 1)T$. An atom with only Q roles is a user and has score at most *b* per unit.
- Atoms with *m* ≥ 1, *j* ≥ 1 and $(m, j) \ne (1, 1)$ have score at most $L_{mj} - 2\sqrt{2bj}$ per unit. Let $c_{\ast}$ be the maximum of 0 and of these numbers for $1 \le m \le j + 1 \le q + 1$. All positive scores of such atoms add up to at most $(2q + 2)c_{\ast}$.
- The remaining atoms with $(m, j) = (1, 1)$ are users, as there is no representative. Their score is at most $1 + 3b - 2\sqrt{2b}$ per unit. The program checks that this is at most $(q-2)/2$, and so is *b*. Users have mass at most $2\delta$, and for the anchor block $d_Bh_B \ge (q-2)\delta$ in (4). So the scores of the users that are not in the preceding item are covered.

As *T* > 4, this gives $0 < 1 - 4((q - 2)b - 1) + (2q + 2)c_{\ast}$. The program finds the right side negative, a contradiction.

## 12. No anchor

Now $f = q + 1$, $n_0 = 2q$, *δ* = 0, there are no users, and *ξ* ≤ 2. P21 and P20, following QLY 21.2, used QLY Proposition 21.1 here. We use Lemma T without anchors instead and proceed at first as for one anchor.

**The count (39) for *r* = 0.** The derivation in P21, Section 10, and the change in Section 10 above use the following facts, which hold for *r* = 0 as well: the inequality (22), which is now (50); the rules (H1) and (H2) and (T1); the facts in (D) on groups and labels; deletion, which uses only *Θ* and $h_B > q - 3$ for a main block; and Lemma H, whose proof speaks only of active colours. Let *d* be the number of active colours.

- If $d < f$, take only $\lambda_0 = -1$. Then all ordinary atoms are low and $\Delta = 0$.
- If $d = f$, there is no inactive colour, and $0 \le \lambda_0 \le 3$ is allowed too. All high atoms outside the main blocks are then counted outside atoms of active colours. By Lemma H those with at most *i* leaf roles have mass at most $4 + 4i$. So

$$\Delta = \sum_{i=0}^{\lambda_0} (N_i - N_{i+1})(4 + 4i) .$$

Let *T* be the mass of all atoms without centre. By (2) such an atom has $q$ or $q + 1$ Q roles, so it costs at most $a_0$. The atoms that are not centred in one of the *d* main blocks have mass at least $n_0 + \xi - d$, and the count of the losses gives (39) as before. The terms with *ξ* are at most $2v_{\ast}\xi$. They are covered, since the coefficient of *ξ* in (50) is at least $q - 1$, and the program checks $q - 9 > 2v$.

**T is larger than 4.** The proof of (40) in P20 holds without anchors. So the steps under the same heading in Section 11 apply word for word with $f = q + 1$ and $n_0 = 2q$, and the program makes the same checks. So *T* > 4.

**An atom of small index.** This step is that of P21, Section 12, which follows QLY 11.3 and 21.2, with the number *J* = 5. Some atom has index at most 5. Otherwise multiply all masses by $2q/N$ and apply (E). Self-contacts are kept, so *j* ≥ 6 still holds for all atoms. Consider the terms on the right of (5).

- *m* = 0: by (2) with *ξ* = 0, either $j = q$ and the term is $-(qu - 2)^2/q \le 0$, or $j = q - 1$, $u \le 1/(q-1)$ and the term is at most $3/(q-1) - 4/q < 0$.
- *m* ≥ 2: the term is at most $1/j - 4/q \le 0$, because $4 \cdot 6 \ge q$.
- *m* = 1: the term is at most $(3 - 4\sqrt{j/q})u$. The centre block *B* has $h_B > q - 2 - j$ by (1), so $\lceil h_B/2 \rceil - 1 \ge c_j = \max(0, \lfloor (q - 2 - j)/2 \rfloor)$. The program checks $3 - 4\sqrt{j/q} < 4c_j/q$ for $6 \le j \le q$.

The centres of a block have mass at most 1. If some term were positive, the right side of (5) would be less than $\tfrac4q\sum (\lceil h_B/2 \rceil - 1) \le \tfrac4q(q^2 - p)$, contrary to (5). So no term is positive, and (5) with $p \le q^2$ gives $p = q^2$. By (E) this is impossible for a strict model.

Let $j_0 \le 5$ be the smallest index of an atom, and fix an atom with this index. By (2) it has a centre. It has $j_0 + 1$ centre or Q roles, and an atom with only Q roles must meet it at one of them as a Q. Each block has Q mass at most 2. So the mass *F* of the atoms with only Q roles is at most $2(j_0 + 1)$.

**The final inequality.** Now use (F) with new values of *τ* and *b*:

$$\tau = .565, \quad b = .21 \quad (q = 22), \qquad \tau = .56, \quad b = .2 \quad (q = 23) .$$

The program checks the condition in (F) and $2/q \le b \le 1$. The numbers *T*, *F* and $j_0$ and the numbers of active colours do not depend on *τ*. Per unit mass an atom with *m* ≥ 1, *j* ≥ 1 contributes to the right side of (F) at most $\Psi_m(j + 1 - m) + \tfrac12L_{mj} - \sqrt{2bj}$. Let $P_0$ be this number at $(1, 1)$, let $V_0$ be the maximum over all other pairs with $1 \le m \le j + 1 \le q + 1$ and $V_3$ the maximum over these pairs with *j* ≥ 3. An atom with *m* = 0 contributes at most

$$W_0 = \Psi_0(q) + \tfrac12(1 - (q-2)b) \quad \text{or} \quad F_0 = \Psi_0(q + 1) + \tfrac12b,$$

with one leaf role or with none, as shown in P21, Section 12. The program checks $P_0 \ge V_0 \ge W_0$, $F_0 \ge V_0 > 0$ and $F_0 \ge V_3 \ge W_0$. Let $\Sigma = \sum d_Bh_B$ over the centre blocks. Then, as in P21,

$$B(q+1) < V_0(2q - T) + (P_0 - V_0)d + W_0(T - F) + F_0F - \tfrac12\Sigma. \qquad (43)$$

*No active colour.* As $W_0 \le V_0$, the right side is at most $2qV_0 + (F_0 - V_0)F$. If $j_0 \le 2$, then *F* ≤ 6. If $j_0 \ge 3$, all atoms have *j* ≥ 3, so $V_0$ may be replaced by $V_3$, and *F* ≤ 12. The program finds both

$$B(q+1) > 2qV_0 + 6(F_0 - V_0), \qquad B(q+1) > 2qV_3 + 12(F_0 - V_3) .$$

*Some active colour.* This is the same step as in P21, Section 12. Put $c' = \min(F_0 - W_0, \tfrac14(q - 3))$. Mass at least $T - 2$ of the atoms without centre is in the main block of each active colour, and the resulting lower bound for *Σ* turns (43) into

$$B(q+1) < V_0(2q - T) + (P_0 - V_0)d + F_0T - c'd(T - 2).$$

Here $4 < T \le 2q$, since a representative has mass at least *ξ* as in P21, and $1 \le d \le q + 1$. For fixed *d* the right side is affine in *T*, and for fixed *T* it is affine in *d*. So its maximum is taken with *T* equal to 4 or $2q$ and *d* equal to 1 or $q + 1$. The program finds each of these four values smaller than $B(q+1)$.

## 13. Tables and program

The program [cycles_twenty_three_colours.py](code/cycles_twenty_three_colours.py) uses only the Python standard library and exact fractions. Square roots are replaced by rational bounds on the unfavourable side. It contains the settings below, lists all index choices for the costs and all lists allowed by Lemma 4, and computes all tests named above. It prints for each row every test with its margin, rounded down to four decimals, and the setting that gives this margin; for the three tests with (F) it prints the first *τ* of the row, not the one used. It ends with an error status if a row or a test is missing, a side condition fails or a margin is not positive. It runs in about half a minute. From the top folder of the repository the command is

```
python3 erdos-555/code/cycles_twenty_three_colours.py
```

With the argument 23 or 24 it treats only that number of colours. The margin of a test is the left side minus the right side of the inequality that has to hold for a contradiction. Where a case needs one of several inequalities for a parameter, the best parameter is taken, and where it needs two inequalities, the smaller margin. Units differ from test to test. The last lines for the two cases are

```
23 colours: all 24 rows closed, smallest margin 0.1008
24 colours: all 25 rows closed, smallest margin 0.0362
```

In the names of the tests, losses means (39), and the sum of the scores is the last step of Section 11. Column f is the number of free colours.

**23 colours: all rows**

| f | r | 1000 tau | margin | tightest test | used besides Lemma T |
|---|---|---|---|---|---|
| 0 | 23 | 776 | 18.5484 | all atoms have three centres | (25) |
| 1 | 22 | 768 | 0.2914 | no ordinary atom | Lemmas 1, 7, 8; (26), (34) |
| 2 | 21 | 768 | 0.1250 | common centre block | (H3), Lemmas 1, 7, 8; (25), (26), (36), (62), (63) |
| 3 | 20 | 752 | 0.1008 | one empty, no edge | (H3), Lemmas 1 to 4, D, P, 7, 8; (25), (26), (36), (58), (60) |
| 4 | 19 | 746 | 0.2499 | one empty, no external pair | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 5 | 18 | 732 | 0.2084 | one empty, external pair | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 6 | 17 | 718 | 0.1730 | d=0, no empty colour | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 7 | 16 | 706 | 0.2390 | one empty, no external pair | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 8 | 15 | 694 | 0.2647 | d=3, no empty colour | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 9 | 14 | 688 | 0.1996 | d=4, no empty colour | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 10 | 13 | 680 | 0.1813 | d=9, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 11 | 12 | 668 | 0.1773 | d=10, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 12 | 11 | 660 | 0.1636 | d=11, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 13 | 10 | 655 | 0.1151 | d=10, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 14 | 9 | 648 | 0.1530 | d=13, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 15 | 8 | 644 | 0.1766 | d=13, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 16 | 7 | 636 | 0.1879 | d=15, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 17 | 6 | 636 | 0.3028 | d=16, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 18 | 5 | 628 | 0.1688 | d=18, no empty colour | Lemmas 1 to 4, D, P; (25), (31) |
| 19 | 4 | 618 | 0.2009 | d=19, no empty colour | Lemmas 1 to 4, D, P; (25), (31) |
| 20 | 3 | 632 | 0.2686 | d=20, losses | Lemmas D, H; (39), (64) |
| 21 | 2 | 628 | 0.8269 | d=21, losses | Lemmas D, H; (39), (64) |
| 22 | 1 | 628 | 0.8857 | centreless mass at most 3/5 | Lemmas D, H; (4), (39) to (41) |
| 23 | 0 | 646; 565 | 0.3472 | an atom of small index | Lemmas D, H; (5), (39) to (41), (43), (E), (F) |

**24 colours: all rows**

| f | r | 1000 tau | margin | tightest test | used besides Lemma T |
|---|---|---|---|---|---|
| 0 | 24 | 772 | 19.4523 | all atoms have three centres | (25) |
| 1 | 23 | 766 | 0.2034 | no ordinary atom | Lemmas 1, 7, 8; (26), (34) |
| 2 | 22 | 752, 792 | 0.0362 | common centre block | (H3), Lemmas 1, 7, 8; (25), (26), (36), (62), (63) |
| 3 | 21 | 754 | 0.0568 | one empty, no edge | (H3), Lemmas 1 to 4, D, P, 7, 8; (25), (26), (36), (58), (60) |
| 4 | 20 | 708, 732 | 0.1076 | one empty, no external pair | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 5 | 19 | 694, 718, 730 | 0.1223 | one empty, external pair | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 6 | 18 | 680, 704, 720 | 0.0635 | one empty, external pair | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 7 | 17 | 668, 692, 704 | 0.1073 | d=1, no empty colour | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 8 | 16 | 676, 684, 704 | 0.1259 | d=3, no empty colour | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 9 | 15 | 666, 678 | 0.0801 | d=4, no empty colour | Lemmas 1 to 4, D, P, 7, 8, 9, 10; (25), (31), (55), (59), (60) |
| 10 | 14 | 662, 666, 678 | 0.0959 | one empty, no external pair | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 11 | 13 | 658, 662 | 0.0772 | one empty, no external pair | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 12 | 12 | 654, 658 | 0.0981 | d=10, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 13 | 11 | 649 | 0.0622 | d=11, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 14 | 10 | 642 | 0.0800 | d=12, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 15 | 9 | 634, 638 | 0.1117 | d=14, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 16 | 8 | 626, 630 | 0.1569 | d=14, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 17 | 7 | 618 | 0.1165 | d=15, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 18 | 6 | 606, 610 | 0.1682 | d=17, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 19 | 5 | 598, 602 | 0.1456 | d=16, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 20 | 4 | 590 | 0.0813 | d=20, no empty colour | Lemmas 1 to 4, D, P, 9; (25), (31), (55) |
| 21 | 3 | 622 | 0.0753 | d=21, losses | Lemmas D, H; (39), (64) |
| 22 | 2 | 622 | 0.6340 | d=22, losses | Lemmas D, H; (39), (64) |
| 23 | 1 | 622 | 0.6748 | centreless mass at most 3/5 | Lemmas D, H; (4), (39) to (41) |
| 24 | 0 | 642; 560 | 0.2604 | an atom of small index | Lemmas D, H; (5), (39) to (41), (43), (E), (F) |

For *f* = 0 to 3 and for $f \ge q - 2$ there are no multipliers. In the last row the second number is the value of *τ* used with (F). For four to $q - 3$ free colours the settings are the following; a triple is $1000(\lambda, \kappa, \eta)$ for Lemma 9.

**23 colours: settings**

| f | 1000 tau, with the triples used for it |
|---|---|
| 4 | 746: (329, 180, 0) |
| 5 | 732: (328, 230, 0) |
| 6 | 718: (326, 180, 0) (81, 50, 0) |
| 7 | 706: (325, 230, 0) (250, 250, 0) (112, 125, 0) |
| 8 | 694: (324, 180, 0) (128, 130, 0) (116, 136, 0) |
| 9 | 688: (323, 230, 0) (160, 130, 0) (100, 100, 0) |
| 10 | 680: (322, 230, 0) (166, 130, 0) (91, 85, 0) |
| 11 | 668: (320, 230, 0) (97, 85, 0) (100, 106, 0) |
| 12 | 660: (319, 230, 0) (97, 86, 0) (78, 68, 0) |
| 13 | 655: (318, 230, 0) (78, 60, 0) |
| 14 | 648: (260, 130, 0) (78, 61, 0) (62, 56, 0) |
| 15 | 644: (160, 211, 0) (62, 44, 0) |
| 16 | 636: (147, 80, 0) (60, 42, 0) |
| 17 | 636: (147, 218, 0) |
| 18 | 628 |
| 19 | 618 |

**24 colours: settings**

| f | 1000 tau, with the triples used for it |
|---|---|
| 4 | 708: (325, 300, 0); 732 |
| 5 | 694: (324, 300, 0); 718; 730 |
| 6 | 680: (322, 180, 0); 704; 720 |
| 7 | 668: (231, 231, 0); 692; 704 |
| 8 | 676: (178, 235, 0); 684; 704 |
| 9 | 666: (135, 105, 0); 678: (85, 91, 0) |
| 10 | 662: (125, 125, 0); 666: (97, 74, 0) (110, 129, 0); 678 |
| 11 | 658: (97, 98, 0); 662: (81, 62, 6) (97, 68, 9) |
| 12 | 654: (87, 81, 0) (100, 81, 3); 658: (66, 49, 6) |
| 13 | 649: (68, 63, 6) (72, 49, 10) |
| 14 | 642: (62, 56, 6) (72, 54, 9) |
| 15 | 634: (47, 35, 9); 638: (43, 25, 12) |
| 16 | 626: (28, 23, 12); 630: (50, 35, 12) |
| 17 | 618: (43, 35, 12) |
| 18 | 606: (0, 80, 0); 610: (25, 29, 16) |
| 19 | 598: (0, 31, 16); 602: (18, 31, 19) |
| 20 | 590: (0, 31, 19) |

In the next two tables the cases of Section 9 are listed with their margins. The number in parentheses is the value of 1000 tau that gives the margin. The last four columns give the values of d for which (31) or Lemma 9 is the better test, each time with the smallest margin.

**23 colours: four to 19 free colours**

| f | one empty, no external pair | one empty, external pair | two or more empty | d by (31) | least margin | d by Lemma 9 | least margin |
|---|---|---|---|---|---|---|---|
| 4 | 0.2499 (746) | 0.4323 (746) | 0.5363 (746) | none |  | 0 to 4 | 1.9792 (746) |
| 5 | 0.2764 (732) | 0.2084 (732) | 0.6910 (732) | none |  | 0 to 5 | 0.4701 (732) |
| 6 | 0.2509 (718) | 0.2265 (718) | 0.8113 (718) | 0 | 0.1730 (718) | 1 to 6 | 0.2989 (718) |
| 7 | 0.2390 (706) | 0.3297 (706) | 0.9388 (706) | 0 to 1 | 0.2416 (706) | 2 to 7 | 0.3441 (706) |
| 8 | 0.2759 (694) | 0.4168 (694) | 1.0506 (694) | 0 to 2 | 0.2929 (694) | 3 to 8 | 0.2647 (694) |
| 9 | 0.3138 (688) | 0.5942 (688) | 1.2406 (688) | 0 to 4 | 0.1996 (688) | 5 to 9 | 0.3209 (688) |
| 10 | 0.2344 (680) | 0.7297 (680) | 1.3932 (680) | 0 to 5 | 0.3137 (680) | 6 to 10 | 0.1813 (680) |
| 11 | 0.2998 (668) | 0.7811 (668) | 1.4709 (668) | 0 to 6 | 0.3320 (668) | 7 to 11 | 0.1773 (668) |
| 12 | 0.4260 (660) | 0.8972 (660) | 1.6048 (660) | 0 to 8 | 0.1897 (660) | 9 to 12 | 0.1636 (660) |
| 13 | 0.6016 (655) | 1.0663 (655) | 1.7852 (655) | 0 to 10 | 0.1151 (655) | 11 to 13 | 0.1315 (655) |
| 14 | 0.7342 (648) | 1.1894 (648) | 1.9242 (648) | 0 to 11 | 0.2269 (648) | 12 to 14 | 0.1530 (648) |
| 15 | 0.9207 (644) | 1.3702 (644) | 2.1143 (644) | 0 to 13 | 0.1766 (644) | 14 to 15 | 0.1947 (644) |
| 16 | 1.0220 (636) | 1.4598 (636) | 2.2226 (636) | 0 to 14 | 0.2592 (636) | 15 to 16 | 0.1879 (636) |
| 17 | 1.2845 (636) | 1.7223 (636) | 2.4850 (636) | 0 to 16 | 0.3028 (636) | 17 | 0.5370 (636) |
| 18 | 1.3760 (628) | 1.4927 (628) | 2.5832 (628) | 0 to 18 | 0.1688 (628) | none |  |
| 19 | 1.4161 (618) | 1.4937 (618) | 2.6312 (618) | 0 to 19 | 0.2009 (618) | none |  |

**24 colours: four to 20 free colours**

| f | one empty, no external pair | one empty, external pair | two or more empty | d by (31) | least margin | d by Lemma 9 | least margin |
|---|---|---|---|---|---|---|---|
| 4 | 0.1076 (732) | 0.2808 (732) | 0.3261 (732) | none |  | 0 to 4 | 2.3382 (708) |
| 5 | 0.1348 (718) | 0.1223 (730) | 0.5296 (730) | none |  | 0 to 5 | 1.0295 (694) |
| 6 | 0.0998 (704) | 0.0635 (720) | 0.6065 (720) | 0 | 0.1292 (720) | 1 to 6 | 0.7286 (680) |
| 7 | 0.1170 (692) | 0.1762 (704) | 0.7812 (704) | 0 to 1 | 0.1073 (704) | 2 to 7 | 0.1203 (668) |
| 8 | 0.1540 (684) | 0.2227 (704) | 0.8011 (684) | 0 to 2 | 0.2914 (704) | 3 to 8 | 0.1259 (676) |
| 9 | 0.1089 (678) | 0.3133 (678) | 0.9813 (678) | 0 to 3 | 0.1382 (678) | 4 to 9 | 0.0801 (678) |
| 10 | 0.0959 (678) | 0.5889 (678) | 1.2569 (678) | 0 to 5 | 0.1674 (678) | 6 to 10 | 0.1039 (666) |
| 11 | 0.0772 (662) | 0.5510 (662) | 1.2542 (662) | 0 to 6 | 0.0847 (662) | 7 to 11 | 0.0868 (662) |
| 12 | 0.2712 (658) | 0.7399 (658) | 1.4521 (658) | 0 to 7 | 0.2620 (658) | 8 to 12 | 0.0981 (658) |
| 13 | 0.3632 (649) | 0.8197 (649) | 1.5524 (649) | 0 to 8 | 0.3152 (649) | 9 to 13 | 0.0622 (649) |
| 14 | 0.4872 (642) | 0.9338 (642) | 1.6827 (642) | 0 to 10 | 0.1850 (642) | 11 to 14 | 0.0800 (642) |
| 15 | 0.6680 (638) | 1.1087 (638) | 1.8669 (638) | 0 to 12 | 0.1302 (638) | 13 to 15 | 0.1117 (638) |
| 16 | 0.7598 (630) | 1.1883 (630) | 1.9654 (630) | 0 to 12 | 0.4112 (630) | 13 to 16 | 0.1569 (626) |
| 17 | 0.7550 (618) | 1.1642 (618) | 1.9702 (618) | 0 to 14 | 0.1537 (618) | 15 to 17 | 0.1165 (618) |
| 18 | 0.8294 (610) | 1.2251 (610) | 2.0507 (610) | 0 to 15 | 0.2017 (610) | 16 to 18 | 0.1682 (610) |
| 19 | 0.8966 (602) | 1.0749 (602) | 2.1235 (602) | 0 to 13 | 0.2046 (602) | 14 to 19 | 0.1456 (598) |
| 20 | 0.8592 (590) | 1.0205 (590) | 2.0943 (590) | 0 to 14 | 0.1080 (590) | 15 to 20 | 0.0813 (590) |

For two and three anchors the margin of (39) is smallest for the largest d:

| colours | f | r | d = 0 | d = f | least margin |
|---|---|---|---|---|---|
| 23 | 20 | 3 | 4.7482 | 0.2686 | 0.2686 |
| 23 | 21 | 2 | 5.4164 | 0.8269 | 0.8269 |
| 24 | 21 | 3 | 4.6708 | 0.0753 | 0.0753 |
| 24 | 22 | 2 | 5.4969 | 0.6340 | 0.6340 |

The other rows, test by test, with the margin for 23 and for 24 colours:

| r or f | test | 23 colours | 24 colours |
|---|---|---|---|
| f = 0 | all atoms have three centres | 18.5484 | 19.4523 |
| f = 1 | ordinary atoms present | 5.0317 | 5.2828 |
| f = 1 | no ordinary atom | 0.2914 | 0.2034 |
| f = 2 | no ordinary atom | 0.1722 | 0.3344 |
| f = 2 | both colours represented | 4.2364 | 4.2859 |
| f = 2 | one colour, one group | 0.1622 | 0.0697 |
| f = 2 | common centre block | 0.1250 | 0.0362 |
| f = 2 | common pure block | 0.1358 | 0.0390 |
| f = 3 | all colours represented | 2.1197 | 1.9202 |
| f = 3 | two or more empty colours | 0.3173 | 0.2295 |
| f = 3 | one empty, external pair | 0.5072 | 0.4773 |
| f = 3 | one empty, both with one group | 0.6856 | 0.6490 |
| f = 3 | one empty, one with one group | 0.3770 | 0.2892 |
| f = 3 | one empty, one not multiple | 0.2987 | 0.2107 |
| f = 3 | one empty, a directed edge | 0.2437 | 0.2038 |
| f = 3 | one empty, no edge | 0.1008 | 0.0568 |
| r = 1 | centreless mass at most 3/5 | 0.8857 | 0.6748 |
| r = 1 | centreless mass 3/5 to 6/5 | 4.0346 | 4.1006 |
| r = 1 | centreless mass 6/5 to 4 | 1.7505 | 1.7142 |
| r = 1 | sum of the scores | 4.6628 | 5.1612 |
| r = 0 | centreless mass at most 3/5 | 1.0745 | 0.5331 |
| r = 0 | centreless mass 3/5 to 6/5 | 5.6240 | 5.8014 |
| r = 0 | centreless mass 6/5 to 4 | 3.0034 | 3.0192 |
| r = 0 | an atom of small index | 0.3472 | 0.2604 |
| r = 0 | no representative, index at most 2 | 2.5002 | 2.3074 |
| r = 0 | no representative, index at least 3 | 9.5248 | 9.8560 |
| r = 0 | some representative | 6.3779 | 6.2018 |

## 14. Conclusion

The rows $f = 0, \dots, q + 1$ cover every number of anchors. In each row a strict model for $q + 1$ colours leads to a contradiction, for *q* = 22 and for *q* = 23. So the largest mass of a model with *k* colours is at most $2(k - 1)$ for *k* = 23 and *k* = 24. By (A) it is at least that number, and the leading coefficient is $k - 1$ for even cycles and for paths. This proves the theorem, given the quoted results of Section 2.

The proof does not extend to 25 colours as it stands, and it gives no information about the error terms.
