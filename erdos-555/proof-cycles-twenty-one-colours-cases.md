# Twenty-one and twenty-two colours: the cases

This is the second part of the proof of the following theorem. The first part is the page [Twenty-one and twenty-two colours](proof-cycles-twenty-one-colours.md).

**Theorem.** Let *k* be 21 or 22. As n and m tend to infinity,

$$R_k(C_{2n}) = 2(k-1)n + o(n), \qquad R_k(P_m) = (k-1)m + o(m).$$

The proof depends on the text [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths) by C. Qiao, Z. Lu and Q. Ying, posted on 22 December 2026, called QLY. That text is not peer reviewed, and the theorem depends on it: an error in one of the results quoted from it would break the proof. What is quoted, what is new and all definitions are in the first part. The page [Twenty colours](proof-cycles-twenty-colours.md) is called P20. Sections 1 to 7, formulas (1) to (38) and Lemmas T, P, 1 to 8 and 5A are in the first part.

Worked out with the help of an AI assistant. No human expert has read this proof.

We assume that a strict model for $q + 1$ colours exists, where *q* is 20 or 21, and choose it as in (B). Recall that *r* is the number of anchors, $f = q + 1 - r$ the number of free colours and $n_0 = q + f - 1$. For each *f* from 0 to $q + 1$ we fix a value of *τ*, listed in Section 13, and derive a contradiction. Each test below is an inequality between numbers that the program computes; its margin is the left side minus the right side. All statements hold for both values of *q*.

A free colour is empty if it has no ordinary atom and represented otherwise. A colour is multiple if it is active and a counted atom is centred there outside the main block. After deletion an active colour that is not multiple costs at most $p_1$. The costs $p_0$ and $v_0$ are the numbers corresponding to $p_1$ and *v* if (H3) is used for *j* ≤ 2. If the least number of centre blocks of an empty colour is known, $\beta_g$ is the bound for its bad blocks from Section 7.

## 8. At most two free colours

The division into cases follows QLY 23.4 and P20, Section 7.

**f = 0** (QLY 23.4). A nonanchor has no centre in a free colour, so by (D) it has at least three centres. Then (25) is false if $B(0) + (q - 1)h > 0$.

**f = 1** (QLY 23.4, except for the payment). Here $n_0 = q$. Two groups would need a common label in another free colour, so there is at most one group. If it exists, Lemma 1 gives $X + D_0 \le 1$, and (26) is false if

$$B(1) + (q - 1)\gamma > p_1 .$$

Suppose there is no ordinary atom. Then Section 7 applies with $s' = 0$ and no excluded block. For *p* as in Lemma 8 let $\nu_3(p)$ be the minimum of 2 and of all $\tilde G_x - mp/2$ with *m* ≥ 3. The proof of Lemma 8 shows that atoms with at least three centres contribute at least $\nu_3(p)$ per unit, since by (23) those in giant blocks contribute at least 3. The other nonanchors except users have mass at most $q - 1$, because by (D) they are centred in the free colour, which has at most $q - 1$ centre blocks. At most 3 of these blocks are bad. So the atoms with three centres have mass at least $1 - \delta$, and as $\nu_3(p) \ge \nu(p) \ge \mu_p$, the total payment is at least $(1 - \delta)\nu_3(p) + (q - 4)\mu_p$. The loss of $2\delta$ at most is covered by $15\delta$. This is a contradiction if for some *p*

$$B(1) + \nu_3(p) + (q - 4)\mu_p > 0 .$$

**f = 2.** Here $r = q - 1$, $n_0 = q + 1$. Call the free colours *g* and *i*. In a colour with two or more groups all ordinary atoms share one label in the other free colour, since an atom has only one label per colour. So its ordinary mass is at most 2 and its cost at most $p_1 + v$; this also bounds the cost of a colour with one group.

*No ordinary atom.* (25) is false if $B(2) > 0$.

*Both colours represented* (QLY 23.4). By the argument in P20, Section 7, under the same heading, $X + D_0 \le 4$. That argument uses Lemma 1 and the capacity rule, and the number of colours does not occur in it. So (26) is false if

$$B(2) + (n_0 - 4)\gamma > 2(p_1 + v) .$$

*Only colour i represented, one group.* Section 7 applies with $s' = 1$. The ordinary atoms and the bare doubles centred in $G_i$ have mass at most 1. The bare doubles with centre colours *g* and *i* outside $G_i$ miss a fixed ordinary atom in colour *i*, so they are in one block of colour *g*, which we exclude. At most 3 blocks are bad. So $u(\mathcal R') + O \ge n_0 - 5 - \delta$, and (36) is false for some *p* if

$$B(2) + \Pi(n_0 - 5, 1) > p_1 .$$

*Only colour i represented, several groups.* Let *E* be the common label of the ordinary atoms, in colour *g*. By Lemma 1 every bare double is centred in *g*. A bare double centred in *g* and *i* misses the atoms of some group in colour *i*, so it is centred in *E*. By (D) there is at most one representative, as its label set would be *E* alone. Section 7 applies with $s' = 0$.

(a) *E* is a centre block. The ordinary atoms, which are Qs in *E*, and the centres of *E* have mass at most $X + (1 - X/2) \le 2$. Let $T \ge 9$ be an integer. If $D_0 \le T$, then (26) is false if the first inequality below holds. If $D_0 > T$, colour *g* has at least $T + 1 \ge 10$ centre blocks. Then (H3) applies to all ordinary atoms, and their cost is at most $2v_0 + M(p_0 - v_0)$. We exclude *E*, so $u(\mathcal R') + O \ge n_0 - 2 - \beta_g(T+1) - \delta$, and (36) is false if the second inequality holds.

$$B(2) + (n_0 - 2 - T)\gamma > p_1 + v, \qquad B(2) + \Pi\bigl(n_0 - 2 - \beta_g(T+1), 0\bigr) > 2v_0 + M(p_0 - v_0) .$$

The program takes the best *T*.

(b) *E* is a pure block. Then no bare double is centred in *g* and *i*, so all of them are in $\mathcal R$ and no block is excluded. If *E* is residual, then $X < z < 1$, and (36) is false if

$$B(2) + \Pi(n_0 - 4, 0) > z\max_j \psi_j .$$

Let *E* be selected. For an anchored colour *α* let $d_\alpha$ be the mass of the bare doubles centred in *g* and *α*, and $t_\alpha$ the mass of the ordinary atoms using a label in colour *α*. By P20, Section 7, case (b), $d_\alpha \le 1 - t_\alpha/2$; the number of colours does not occur in that argument. An ordinary atom uses *E* and $j - 1$ labels in anchored colours. Summing over the $q - 1$ anchored colours, $D_0 \le q - 1 - \tfrac12\sum (j_x - 1)u_x$ over ordinary *x*. With (35),

$$O \ge 2 - \tfrac12\sum (3 - j_x)u_x - \delta .$$

If colour *g* has at most *b* bad blocks, then also $u(\mathcal R') + O \ge n_0 - X - b - \delta$. Let $\psi_j'$ be the maximum of $-2$ and of all $-\tilde G_x$ over the index choices for ordinary atoms of index *j* with $k' - b' - e' \ge 1$. These numbers may be negative, but they are cost bounds not below $-2$, as used in the proof of Lemma 8. Take *p* with $\mu_p > 0$ and *y* equal to 0 or to $\nu(p) - \mu_p$. Lemma 8 gives

$$B(2) + (n_0 - b)\mu_p + 2y < \sum u_x\bigl(\psi_{j_x}' + \mu_p + \tfrac12(3 - j_x)y\bigr) - \bigl((x_0 - \tau)^{+}\bigr)^2,$$

with $x_0$ the mass of the representative, or 0. As $X \le 2$, the right side is at most $2W + M(\psi_1' + \mu_p + y - W)$, where *W* is the maximum of 0 and of $\psi_j' + \mu_p + \tfrac12(3-j)y$ for *j* ≥ 2.

Let *o* ≥ 0 be an integer. If $O > o$, then, as in (25) with $\gamma O$ in place of $hZ$, we get $B(2) + \gamma o < p_1 + v$. If $O \le o$, then (35) gives $D_0 > n_0 - 4 - o$, and we may take $b = \beta_g((n_0 - 3 - o)^{+})$. So the case is impossible if for some *o*, *p* and *y*

$$B(2) + \gamma o > p_1 + v, \qquad B(2) + (n_0 - b)\mu_p + 2y > 2W + M(\psi_1' + \mu_p + y - W) .$$

## 9. Three and more free colours

### 9.1 Three free colours

The cases follow QLY 24.3 and P20, Section 8. Here $n_0 = q + 2$ and *L* = 3; the program checks the latter.

*All three colours represented.* As in the proof of Lemma 6, $X + D_0 \le 3L + 3 = 12$. So (26) is false if $B(3) + (n_0 - 12)\gamma > 3\max(P, U)$.

*Two or three empty colours.* (25) is false if $B(3) > \max(P, U)$.

*Exactly one empty colour g, and the other two, i and i′, form an external pair.* By Section 6 the cost is at most $\max(A, A_1, 2U)$, and (25) is false if $B(3)$ is larger.

From now on there is exactly one empty colour *g* and no external pair.

*Both other colours have one group.* Use (38) with $s' = 2$.

*One has one group, the other several.* The second one costs at most $\max(P, U)$. Let $M_0$ be the smaller of the numbers (37) for $s' = 1$ and two or three groups. The test is

$$B(3) + \Pi(M_0, 1) > p_1 + \max(P, U) .$$

*Both have several groups.* Let $M_0$ be the smallest of the numbers (37) for $s' = 0$ and the pairs (2, 2), (2, 3), (3, 3) of numbers of groups. Deletion may be combined with Lemma 8, because *Θ* occurs in (34).

If one of the two is not multiple, that is, inactive or active without counted outside atoms, the test is

$$B(3) + \Pi(M_0, 0) > \max(P, U) + \max(p_1, U) .$$

Let both be multiple. We write $i \to i'$ if a representative of *i* has its label in colour *i′*. If $i \to i'$ or $i' \to i$, the two colours cost at most $p_1 + 3v + (p_1 - 2v)^{+}$. This is shown in P20, Section 8, for three free colours; the number of colours does not occur in that argument. The test is

$$B(3) + \Pi(M_0, 0) > p_1 + 3v + (p_1 - 2v)^{+} .$$

*Both multiple and no edge.* Then, as in P20, all labels of representatives of *i* and *i′* are in *g*, and each of the two colours has one representative, $x_i$ or $x_{i'}$, with a label $E_i$ or $E_{i'}$ in *g* that all counted outside atoms of the colour use. We have $X \le 6$. Let $T \ge 11$ be an integer. If $D_0 \le T$, then (26) is false if

$$B(3) + (n_0 - 6 - T)\gamma > 2P .$$

Let $D_0 > T$. Take two ordinary atoms in different groups of *i*. A bare double centred in *i* and *i′* misses one of them in colour *i*, so it is centred in the block of one of them in colour *i′*. So these doubles have mass at most 2. By Lemma 1 all other bare doubles are centred in *g*. They have mass more than $T - 2$, so colour *g* has at least $T - 1 \ge 10$ centre blocks.

A bare double *y* centred in *g* and *i* is centred in $E_i$: in colour *i* it misses $x_i$ or a counted outside atom, both are in $E_i$ in colour *g*, and *y* has no positive role in the other colours, where these two atoms are never centres. The same holds for *i′*. So the bare doubles with centre colour *g* and a free second one lie in at most two blocks, which we exclude, and some bare double is centred in *g* outside $E_i$ and $E_{i'}$ and in an anchored colour. By the argument in P20, Section 8, for the last case with three free colours, it follows that all counted outside atoms of *i* are in one block $F_i$, and those of *i′* in one block $F_{i'}$; the number of colours does not occur there.

The four blocks $M_i, F_i, M_{i'}, F_{i'}$ have centres of mass at most 4, and all counted ordinary atoms are centred in them. A bare double of *i* and *i′* centred in none of the four meets $x_i$ only in colour *i′*, so all of these are in one block, and their mass is at most 1. The two excluded blocks and the bad blocks have centres of mass at most 1 each. Hence $u(\mathcal R')$, *O* and the deleted ordinary mass add up to at least $n_0 - 7 - \beta_g(T - 1) - \delta$. Deleted atoms leave a gain of 5 per unit, more than any $\mu_p$. Since colour *g* has at least 10 selected blocks, (H3) applies to the representatives and to the counted outside atoms. So each colour costs at most $v + v_0 + M(p_0 - v)$, and (36) is false if

$$B(3) + \Pi\bigl(n_0 - 7 - \beta_g(T - 1), 0\bigr) > 2\bigl(v + v_0 + M(p_0 - v)\bigr) .$$

The program takes the best *T*.

### 9.2 Four up to q − 3 free colours

For each *f* in this range one value of *τ* is fixed, and the following cases exhaust all possibilities. The division is that of QLY 24.1, 24.3 and 24.4.

1. Two or more colours are empty. Then (25) is false if $B(f) > (f - 2)\max(P, U)$.
2. Exactly one colour is empty and two of the others form an external pair. By Section 6 these two cost at most $\max(A, A_1, 2U)$. So (25) is false if

$$B(f) > (f - 3)\max(P, U) + \max(A, A_1, 2U) .$$

3. Exactly one colour is empty and there is no external pair. For *f* ≤ 9 use (38) for all numbers of groups. For *f* ≥ 10 there is no payment; for each number *c* from 0 to $f - 1$ of colours with several groups the test is $B(f) > (f - 1 - c)p_1 + c\max_{g \ge 2}\max(\pi(g), \pi'(g))$.
4. All colours are active. Then (28) decides.
5. All colours are represented and $d < f$ of them are active. For each $d = 0, \dots, f - 1$ use (31), and if this fails use Lemma 6.

## 10. Two or three anchors

This covers $f = q - 1$ and $f = q - 2$. The section replaces QLY 23.1 and P20, Section 10. That an atom with *j* = 2 loses if several representatives force it to use their labels is the principle behind the prices of QLY 24.2; the total count and Lemma H are new. The lemmas are also used for one anchor. So let $1 \le r \le 3$, and let *d* be the number of active colours, $0 \le d \le f$. In Section 5 the deletion and the refinement by the row were derived for *r* ≥ 2 from (22), and they hold for *r* = 1 in the same way.

**Leaf roles.** An ordinary atom of index *j* has $q - j$ leaf roles. Fix an integer $\lambda_0$ with $-1 \le \lambda_0 \le r - 1$. An ordinary atom is called high if it has at most $\lambda_0$ leaf roles, and low otherwise. So the low atoms are those with $j < q - \lambda_0$. In this section let

$$\hat v = \max_{2 \le j < q - \lambda_0} \psi_j, \qquad \hat w = \max_{3 \le j < q - \lambda_0} \psi_j, \qquad v_{\ast} = \max_{j \ge 2} \psi_j ,$$

and let *ρ* be a number with $0 \le \rho \le \hat v - \hat w$.

**Lemma H (atoms with few leaf roles).** Let $\lambda \ge 0$. The counted outside atoms of active colours that have at most *λ* leaf roles have total mass at most $4 + 4\lambda$.

*Proof.* Let $H_i$ be the mass of these atoms centred in the active colour *i*, and let $R_i$ be a representative of *i* with label $D_i$. Two representatives $R_i$, $R_k$ of different colours meet in $M_i$, in $M_k$ or at a common label. Write $i \to k$ if $R_k$ is in $M_i$ or $D_i = D_k$. Then $i \to k$ or $k \to i$ for every pair.

Let $i \to k$ and let *y* be counted in $H_i$. By (D) it uses $D_i$. If $D_i = D_k$, then *y* uses $D_k$. Otherwise $R_k$ is in $M_i$ and *y* is not, so they do not meet in colour *i*. The only centre role of *y* is in colour *i*, and *y* does not use the label $M_k$, because it is counted. So *y* uses $D_k$ or is a leaf of $M_k$. Let $l_{ik}$ be the mass of the atoms counted in $H_i$ that are leaves of $M_k$. Then $\sum_k l_{ik} \le \lambda H_i$. The atoms counted in $H_k$ use $D_k$ as well, so the capacity of this label gives

$$H_k + \sum_{i \to k} (H_i - l_{ik}) \le 2 .$$

In particular $H_k \le 2$. Multiply by $H_k$ and add over *k*. With $Y = \sum H_k$ the products $H_iH_k$ over $i \to k$ add up to at least $\tfrac12(Y^2 - \sum H_k^2)$, and $\sum_k H_k\sum_i l_{ik} \le 2\lambda Y$. So $\tfrac12Y^2 \le 2Y + 2\lambda Y$. ∎

**Inactive colours.** (i) By (1) the centre block of an atom with *j* = 2 has mass more than $q - 2$. Three such blocks do not fit into one colour, since $3(q - 2) > 2q + 2$. So the atoms with *j* = 2 centred in one colour have mass at most 2. (ii) Let $\lambda < r$. An ordinary atom with at most *λ* leaf roles is a Q in at least $r - \lambda$ anchored colours. It meets these anchors only as leaves of its centre block. So in one free colour at most $\lfloor r/(r - \lambda) \rfloor$ blocks are centre blocks of such atoms, and these atoms have mass at most this number.

**The loss.** Use deletion. For a nonanchor that is neither a representative nor a user let its loss be $\hat v$ minus its cost, where deleted atoms and atoms with *m* ≥ 2 have cost at most 0. Let *T* be the mass of the atoms without centre that are not users; *T* = 0 for *r* ≥ 2. They are treated separately and have no loss. For an active colour *i* let $a_i$ and $n_i$ be the mass and the number of its representatives and $Y_i$ the mass of its counted outside atoms.

*The main block.* The nonanchors centred in $M_i$ that are not representatives have a mass $b_i \le 1 - a_i$ and cost at most $v_{\ast}$ per unit. We compare the cost of the nonanchors centred in $M_i$ with $\hat v(a_i + b_i) + (p_1 - \hat v)$. The difference is at least $(p_1 - \hat v)(1 - a_i) - (v_{\ast} - \hat v)b_i \ge (p_1 - v_{\ast})(1 - a_i)$. This is the loss of the main block. If $n_i = 1$, it is increased by the saving $((a_i - \tau)^{+})^2$.

*Low outside atoms of active colours.* All outside atoms of *i* use all labels of representatives of *i*, and $Y_i \le 2 - a_i$ if $n_i = 1$. If $n_i = 2$, at most one of them has *j* = 2, since its labels are the two labels of the representatives. Let $u \le 1$ be its mass. It meets itself in three colours, so by (T1) we may take $\lambda = 2u$ in the refinement, and it saves $\varphi_2(2u)$ per unit. If $n_i \ge 3$, all have *j* ≥ 3. A low atom with *j* ≥ 3 has loss at least $\hat v - \hat w \ge \rho$. Hence, if all outside atoms of *i* are low, the total loss in colour *i* is at least $\rho Y_i - \vartheta$, where *ϑ* is the maximum of 0 and of the numbers

$$\max_{0 \le u \le 1}\bigl(\rho u - \tfrac12((2u - c)^{+})^2\bigr), \qquad 2\rho - (p_1 - v_{\ast}) + M(p_1 - v_{\ast} - \rho) .$$

The second one comes from $n_i = 1$, where we use only that outside atoms have nonnegative loss: it is the maximum over $a_i$ of $\rho(2 - a_i) - (p_1 - v_{\ast})(1 - a_i) - ((a_i - \tau)^{+})^2$.

*Low atoms of inactive colours.* By (i) all but a mass of at most 2 in each inactive colour have loss at least *ρ*, and the rest has nonnegative loss.

*High atoms.* For $0 \le i \le \lambda_0$ let $N_i$ be the largest of $\hat v - \rho$ and $\psi_{q-i}, \psi_{q-i-1}, \dots, \psi_{q-\lambda_0}$, and put $N_{\lambda_0+1} = \hat v - \rho$. A high atom with *i* leaf roles has loss at least $\hat v - \psi_{q-i} \ge \rho - (N_i - N_{\lambda_0+1})$. By Lemma H and (ii) the high atoms outside the main blocks with at most *i* leaf roles have mass at most $4 + 4i + (f - d)\lfloor r/(r - i) \rfloor$. So, summing by parts, the high atoms fall short of the loss *ρ* per unit, and of loss 0 as well, by at most

$$\Delta = \sum_{i=0}^{\lambda_0} (N_i - N_{i+1})\bigl(4 + 4i + (f - d)\lfloor r/(r - i) \rfloor\bigr) .$$

*All other atoms* that are not centred in a main block have cost at most 0 and loss at least $\hat v \ge \rho$.

The nonanchors not centred in one of the *d* main blocks have mass at least $n_0 + \delta + \xi - d$; of these at most $2\delta$ are users and *T* have no centre. So all losses together are at least

$$\rho(n_0 - \delta - d - T - 2(f - d)) - \vartheta d - \Delta = \rho(q - 1 - f + d - T - \delta) - \vartheta d - \Delta .$$

Let $a_0$ be the maximum of 0 and of $-\tilde G_x$ over the index choices with *m* = 0, $k' + l = q$. Let *r* = 1. An atom without centre can meet the anchor only in the anchor block, since the anchor is a leaf in every other colour. So if it is not a user, it is a leaf there, and by (2) this is its only leaf role. So the atoms counted in *T* have one leaf role and *q* Q roles, none at an anchor block. So they cost at most $a_0$. Altogether the cost of all nonanchors except users is at most

$$\hat v(n_0 + \delta + \xi) + (p_1 - \hat v)d + (a_0 - \hat v)^{+}T - \rho(q - 1 - f + d - T - \delta) + \vartheta d + \Delta .$$

The terms with *δ* and *ξ* are at most $2v_{\ast}(\delta + \xi)$. For *r* ≥ 2 they are covered by (25), as $\kappa > 2v$. So the model is impossible if for some $\lambda_0$ and *ρ*

$$B(f) - \hat vn_0 - (p_1 - \hat v)d - (a_0 - \hat v)^{+}T + \rho(q - 1 - f + d - T) - \vartheta d - \Delta > 0 . \qquad (39)$$

For $f = q - 2$ and $f = q - 1$ the program finds this with *T* = 0 for every $d = 0, \dots, f$. It tries all $\lambda_0$ and the 17 values $\rho = a(\hat v - \hat w)/16$.

## 11. One anchor

This section follows QLY 21.2 and Section 11, and P20, Section 11. The use of (39) for small *T* and the constants are new.

Now $f = q$, $n_0 = 2q - 1$, and *δ* < 1, *ξ* ≤ 2 by (T5). In (22) we have $\tfrac12u(R) \le q + 1$. So the coefficients of *δ* and *ξ* there are at least $q - 5$, and after paying users, who cost at most $4\delta$, at least $q - 9$. The program checks $q - 9 > 2v$. So (39) may be used here as well.

**The mass of representatives and centreless atoms.** Let $\mathcal T$ be the set of the atoms without centre that are not users, *T* its mass, and *A* the mass of all representatives, so $A \le f$. The proof of (20) in P20, Section 11, shows for one anchor and for none: if $T > .344$, then

$$(T - .344)A \le T^2 + 2T . \qquad (40)$$

That proof uses the two identities (2) only in the form $\sum u_x(\rho_x + \eta_x) = (1 - \xi)T + F - \sum j_xu_x^2$ over $\mathcal T$, where *F* is the mass of the atoms with only Q roles, and the number of colours does not occur in it. It is Lemma 11.1 of QLY in a special case.

**T is larger than 3.** The program checks $a_0 > v$.

- *T* ≤ 3/5. The left side of (39) decreases in *T*. The program finds it positive at $T = 3/5$ for each $d = 0, \dots, q$.
- 3/5 ≤ *T* ≤ 3. With *ρ* = 0 and without any loss the cost is at most $v(n_0 + \delta + \xi) + (p_1 - v)A + (a_0 - v)T$. So it is enough that

$$B(q) - vn_0 - (p_1 - v)A - (a_0 - v)T > 0 . \qquad (41)$$

  Let $g(T) = (T^2 + 2T)/(T - .344)$, so $A \le g(T)$. This function is convex, it decreases for *T* up to 6/5, and $g(6/5)$ and $g(3)$ are smaller than 6; the program checks this. Divide the interval from 3/5 to 6/5 into 12 equal parts. On each part the program finds (41) with $\min(q, g)$ at the left end in place of *A* and with *T* at the right end. For $6/5 \le T \le 3$ it finds (41) with 6 in place of *A* and 3 in place of *T*.

So *T* > 3.

**The scores** (QLY 21.2). Let *U* be the anchor. An atom of $\mathcal T$ is not a user, so its only leaf role is in the anchor block, and *j* = $q - 1$. Use (4) with $b = 6/25$. The left side is positive. We bound the terms on the right, which we call scores; the terms $-u_xe_x$ are dropped.

- The anchor has *j* = 0, *m* = 1, and score $(1 + 2b)u - 2b \le 1$.
- An atom without centre and with one leaf role has $u_x \le 1/(q-1)$ by (2). Its score per unit mass is $2 + qb - (q-1)u - 2b/u$. This increases up to $u = 1/(q-1)$, because $2b(q - 1) > 1$, and there it is $1 - (q - 2)b < 0$. So $\mathcal T$ has total score at most $-((q-2)b - 1)T$. An atom with only Q roles is a user, has $u_x \le 2/q$ and score at most *b* per unit in the same way, since $b \ge 2/q$.
- Let *m* ≥ 1, *j* ≥ 1 and $(m, j) \ne (1, 1)$. The score per unit is at most $L_{mj} - 2\sqrt{2bj}$. Let $c_{\ast}$ be the maximum of 0 and of these numbers for $1 \le m \le j + 1 \le q + 1$. All positive scores of such atoms add up to at most $(2q + 2)c_{\ast}$, as $N \le 2q + 2$.
- A representative of mass *x*. An atom of $\mathcal T$ meets it as a Q in its centre block, where Qs have mass at most $2 - 2x$, or at its label, where they have mass at most $2 - x$. So $3 < T \le 4 - 3x$ and $x < 1/3$. The score per unit $1 + 3b - x - 2b/x$ increases for $x^2 < 2b$ and is $\tfrac23 - 3b < 0$ at $1/3$. So representatives have negative score.
- Users with $(m, j) = (1, 1)$ have score at most $1 + 3b - 2\sqrt{2b}$ per unit, and users with only Q roles at most *b*. The program checks that the first number is at most $(q-2)/2$, and so is $b < 1$. Users have mass at most $2\delta$, and for the anchor block $d_Bh_B \ge (q-2)\delta$. So these scores are covered.

Therefore $0 < 1 - 3((q - 2)b - 1) + (2q + 2)c_{\ast}$. The program finds the right side negative, a contradiction.

## 12. No anchor

This section follows QLY 21.2 and Section 11, and P20, Section 11, with other constants. Now $f = q + 1$ and there are no users. We use (G) with the value of *τ* in the table. Let $p_1$, *v* and $a_0$ be the largest values of $-G_x$ from (G) for ordinary atoms with *j* = 1, for those with *j* ≥ 2 and for atoms with *m* = 0. The program checks $G_x \ge 0$ for *m* ≥ 2 and $p_1 > v$, $a_0 > v$. With *T*, *A*, *F* as in Section 11, (G) gives

$$B(q+1) < 2qv + (p_1 - v)A + (a_0 - v)T, \qquad (42)$$

because $(2q + 2\tau - 2z + \xi)\xi$ is larger than $v\xi$.

**T is larger than 3.** Let $A_0(T)$ be the number for which (42) with $A = A_0(T)$ is an equality. It is affine and decreasing in *T*, and $A > A_0(T)$. Let $A_0(T_1) = q + 1$. As $A \le q + 1$, we have $T > T_1$, and the program checks $.344 < T_1 < 3$. If *T* ≤ 3, then by (40) the function

$$(T - .344)A_0(T) - T^2 - 2T$$

is not positive at *T*. But it is concave, and the program finds it positive at $T_1$ and at 3. So *T* > 3.

**An atom of small index.** Let *J* be 4 for *q* = 20 and 5 for *q* = 21, so $4(J + 1) \ge q$. We show that some atom has $j \le J$. Otherwise multiply all masses by $2q/N$ and apply (E). Self-contacts are kept, so $j \ge J + 1$ still holds for all atoms. Consider the terms on the right of (5).

- *m* = 0: by (2) with *ξ* = 0, either *j* = *q* and the term is $-(qu - 2)^2/q \le 0$, or $j = q - 1$, $u \le 1/(q-1)$ and the term is at most $3/(q-1) - 4/q < 0$.
- *m* ≥ 2: the term is at most $1/j - 4/q \le 0$.
- *m* = 1: the term is at most $(3 - 4\sqrt{j/q})u$. The centre block *B* has $h_B > q - 2 - j$ by (1), so $\lceil h_B/2 \rceil - 1 \ge c_j = \max(0, \lfloor (q - 2 - j)/2 \rfloor)$. The program checks $3 - 4\sqrt{j/q} < 4c_j/q$ for $J + 1 \le j \le q$.

The centres of a block have mass at most 1. If some term were positive, the right side of (5) would be less than $\tfrac4q\sum (\lceil h_B/2 \rceil - 1) \le \tfrac4q(q^2 - p)$, contrary to (5). So no term is positive, and (5) with $p \le q^2$ gives $p = q^2$. By (E) this is impossible for a strict model.

Fix an atom with $j \le J$. By (2) it has a centre. It has at most $J + 1$ centre or Q roles, and an atom with only Q roles must meet it at one of them as a Q. Each block has Q mass at most 2. So $F \le 2(J + 1)$.

**The final inequality.** Now use (F) with $\tau = .6$, $b = .215$ for *q* = 20 and $\tau = .57$, $b = .205$ for *q* = 21. The program checks the condition in (F) and $b \ge 2/q$. The numbers *T*, *F* and *A* do not depend on *τ*. Per unit mass an atom with *m* ≥ 1, *j* ≥ 1 contributes to the right side of (F) at most $\Psi_m(j + 1 - m) + \tfrac12L_{mj} - \sqrt{2bj}$. Let $P_0$ be this number at $(1, 1)$ and $V_0$ the maximum over all other pairs with $1 \le m \le j + 1 \le q + 1$. As in Section 11 an atom with *m* = 0 contributes at most

$$W_0 = \Psi_0(q) + \tfrac12(1 - (q-2)b) \quad \text{or} \quad F_0 = \Psi_0(q + 1) + \tfrac12b,$$

with one leaf role or with none. The program checks $P_0 \ge V_0 \ge W_0$ and $F_0 \ge V_0 > 0$. Let *d* be the number of active colours and $\Sigma = \sum d_Bh_B$ over centre blocks. Since $C \ge p$ and $V_0 < 2q$,

$$B(q+1) < V_0(2q - T) + (P_0 - V_0)d + W_0(T - F) + F_0F - \tfrac12\Sigma. \qquad (43)$$

*No active colour.* The right side is at most $2qV_0 + 2(J + 1)(F_0 - V_0)$. The program finds $B(q+1)$ larger.

*Some active colour.* Take a representative of an active colour *i*. At most mass 2 of $\mathcal T$ uses its label, so mass at least $T - 2$ of $\mathcal T$ is in $M_i$, as Q or as leaf. An atom of $\mathcal T$ has at most one leaf role, so the leaves in all main blocks together have mass at most $T - F$. The Qs in $M_i$ have mass at most $2d_B$, and $h_B \ge q - 3$ by (1). So $\Sigma \ge \tfrac12(q - 3)(d(T - 2) - (T - F))^{+}$. Put $c' = \min(F_0 - W_0, \tfrac14(q - 3))$. Then

$$W_0(T - F) + F_0F - \tfrac12\Sigma \le F_0T - (F_0 - W_0)(T - F) - c'\bigl(d(T - 2) - (T - F)\bigr) \le F_0T - c'd(T - 2),$$

and (43) requires

$$B(q+1) < V_0(2q - T) + (P_0 - V_0)d + F_0T - c'd(T - 2).$$

Here $3 < T \le 2q$, since a representative has mass at least *ξ*: otherwise removing it would leave a strict model with fewer atoms. Also $1 \le d \le q + 1$. For fixed *d* the right side is affine in *T*, and for fixed *T* it is affine in *d*. So its maximum is taken with *T* equal to 3 or $2q$ and *d* equal to 1 or $q + 1$. The program finds each of these four values smaller than $B(q+1)$.

## 13. Tables and program

The program [cycles_twenty_one_colours.py](code/cycles_twenty_one_colours.py) uses only the Python standard library and exact fractions. Square roots are replaced by rational bounds on the unfavourable side. It lists all index choices for the costs, all lists allowed by Lemma 4, and all tests named above. It prints each row with its margin and each test with its margin, rounded down to four decimals. It ends with an error status if a row is missing, a side condition fails or a margin is not positive. It runs in less than half a minute. From the top folder of the repository the command is

```
python3 erdos-555/code/cycles_twenty_one_colours.py
```

With the argument 21 or 22 it treats only that number of colours. The margin of a test is the left side minus the right side of the inequality that has to hold for a contradiction; where a case needs one of several inequalities for a parameter, the best parameter is taken, and where it needs two inequalities, the smaller margin. Units differ from test to test. The last lines for the two cases are

```
21 colours: all 22 rows closed, smallest margin 0.0533
22 colours: all 23 rows closed, smallest margin 0.0229
```

In the names of the tests, total means (31), pairs means Lemma 6 and losses means (39). Column f is the number of free colours.

**21 colours**

| f | r | 1000 tau | margin | tightest test | used besides Lemma T |
|---|---|---|---|---|---|
| 0 | 21 | 796 | 16.8429 | all atoms have three centres | (25) |
| 1 | 20 | 792 | 0.3756 | no ordinary atom | Lemmas 1, 7, 8; (26), (36) |
| 2 | 19 | 792 | 0.1866 | common pure block, selected | (H3), Lemmas 1, 7, 8; (25), (26), (36) |
| 3 | 18 | 786 | 0.2434 | one empty, no edge | (H3), Lemmas 1 to 4, P, 7, 8; (25), (26), (36), (38) |
| 4 | 17 | 774 | 0.1461 | one empty, no external pair | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 5 | 16 | 770 | 0.1731 | one empty, no external pair | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 6 | 15 | 730 | 0.2307 | one empty, no external pair | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 7 | 14 | 728 | 0.2298 | d = 6, pairs | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 8 | 13 | 722 | 0.1581 | d = 5, total | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 9 | 12 | 708 | 0.2387 | d = 6, total | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 10 | 11 | 692 | 0.2402 | d = 7, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 11 | 10 | 690 | 0.2290 | d = 9, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 12 | 9 | 676 | 0.2367 | d = 10, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 13 | 8 | 680 | 0.3417 | d = 12, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 14 | 7 | 670 | 0.4119 | d = 13, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 15 | 6 | 664 | 0.5525 | d = 14, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 16 | 5 | 656 | 0.4869 | d = 15, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 17 | 4 | 646 | 0.4580 | d = 16, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 18 | 3 | 672 | 0.2530 | d = 18, losses | Lemma H; (39) |
| 19 | 2 | 670 | 0.8505 | d = 19, losses | Lemma H; (39) |
| 20 | 1 | 630 | 0.0533 | score of a representative | Lemma H; (4), (39) to (41) |
| 21 | 0 | 670, 600 | 0.2000 | an atom of small index | (E), (F), (G) instead of Lemma T; (40), (42), (43) |

**22 colours**

| f | r | 1000 tau | margin | tightest test | used besides Lemma T |
|---|---|---|---|---|---|
| 0 | 22 | 796 | 17.4414 | all atoms have three centres | (25) |
| 1 | 21 | 772 | 0.3099 | no ordinary atom | Lemmas 1, 7, 8; (26), (36) |
| 2 | 20 | 772 | 0.1162 | common pure block, selected | (H3), Lemmas 1, 7, 8; (25), (26), (36) |
| 3 | 19 | 778 | 0.1196 | one empty, external pair | (H3), Lemmas 1 to 4, P, 7, 8; (25), (26), (36), (38) |
| 4 | 18 | 768 | 0.0486 | one empty, no external pair | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 5 | 17 | 748 | 0.1360 | all active | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 6 | 16 | 726 | 0.1129 | one empty, no external pair | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 7 | 15 | 715 | 0.0229 | d = 6, pairs | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 8 | 14 | 709 | 0.1301 | d = 7, pairs | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 9 | 13 | 698 | 0.1325 | d = 8, pairs | Lemmas 1 to 8, 5A, P; (25), (28), (31), (38) |
| 10 | 12 | 684 | 0.1917 | d = 9, pairs | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 11 | 11 | 670 | 0.1986 | d = 10, pairs | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 12 | 10 | 666 | 0.1583 | d = 11, pairs | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 13 | 9 | 656 | 0.1462 | d = 12, pairs | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 14 | 8 | 654 | 0.1827 | d = 12, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 15 | 7 | 656 | 0.2547 | d = 14, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 16 | 6 | 650 | 0.3735 | d = 15, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 17 | 5 | 640 | 0.2322 | d = 16, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 18 | 4 | 632 | 0.1434 | d = 17, total | Lemmas 1 to 6, 5A, P; (25), (28), (31) |
| 19 | 3 | 659 | 0.0536 | d = 19, losses | Lemma H; (39) |
| 20 | 2 | 659 | 0.6498 | d = 20, losses | Lemma H; (39) |
| 21 | 1 | 646 | 0.0533 | score of a representative | Lemma H; (4), (39) to (41) |
| 22 | 0 | 650, 570 | 0.1339 | no representative | (E), (F), (G) instead of Lemma T; (40), (42), (43) |

For four to $q - 3$ free colours the cases of Section 9.2 have the following margins. If no *d* is given for Lemma 6, that lemma is not used in the row. The last four columns give the values of d settled by (31) with the smallest margin, and the values of d settled by Lemma 6 with the smallest margin.

**21 colours**

| f | all active | one empty, no external pair | one empty, external pair | two or more empty | d by (31) | least margin | d by Lemma 6 | least margin |
|---|---|---|---|---|---|---|---|---|
| 4 | 0.1634 | 0.1461 | 0.4178 | 0.8493 | none |  | 0 to 3 | 1.5397 |
| 5 | 0.3877 | 0.1731 | 0.5312 | 1.0755 | 0 | 0.2620 | 1 to 4 | 0.2811 |
| 6 | 0.4572 | 0.2307 | 0.5463 | 1.1065 | 0 to 1 | 0.2569 | 2 to 5 | 0.2985 |
| 7 | 0.7878 | 0.3299 | 0.8123 | 1.3765 | 0 to 3 | 0.2481 | 4 to 6 | 0.2298 |
| 8 | 0.8892 | 0.4591 | 1.0018 | 1.5741 | 0 to 5 | 0.1581 | 6 to 7 | 0.2045 |
| 9 | 1.3074 | 0.5820 | 1.1049 | 1.7095 | 0 to 6 | 0.2387 | 7 to 8 | 0.4104 |
| 10 | 1.4949 | 0.6230 | 1.1320 | 1.7693 | 0 to 7 | 0.2402 | 8 to 9 | 0.4316 |
| 11 | 1.8393 | 0.8704 | 1.3776 | 2.0189 | 0 to 9 | 0.2290 | 10 | 0.3152 |
| 12 | 2.0075 | 0.9066 | 1.4014 | 2.0714 | 0 to 10 | 0.2367 | 11 | 0.2709 |
| 13 | 2.2067 | 1.2527 | 1.7510 | 2.4128 | 0 to 12 | 0.3417 | none |  |
| 14 | 2.1986 | 1.3389 | 1.8283 | 2.5106 | 0 to 13 | 0.4119 | none |  |
| 15 | 2.7147 | 1.4891 | 1.9731 | 2.6677 | 0 to 14 | 0.5525 | none |  |
| 16 | 2.2768 | 1.5874 | 1.7618 | 2.7751 | 0 to 15 | 0.4869 | none |  |
| 17 | 2.8012 | 1.5927 | 1.7258 | 2.7939 | 0 to 16 | 0.4580 | none |  |

**22 colours**

| f | all active | one empty, no external pair | one empty, external pair | two or more empty | d by (31) | least margin | d by Lemma 6 | least margin |
|---|---|---|---|---|---|---|---|---|
| 4 | 0.0560 | 0.0486 | 0.2836 | 0.7665 | none |  | 0 to 3 | 1.3431 |
| 5 | 0.1360 | 0.1522 | 0.3768 | 0.8846 | 0 | 0.1633 | 1 to 4 | 0.5340 |
| 6 | 0.3444 | 0.1129 | 0.4184 | 0.9868 | 0 to 1 | 0.1190 | 2 to 5 | 0.1184 |
| 7 | 0.5101 | 0.1448 | 0.5517 | 1.1424 | 0 to 2 | 0.2255 | 3 to 6 | 0.0229 |
| 8 | 0.8480 | 0.2248 | 0.7484 | 1.3512 | 0 to 4 | 0.1456 | 5 to 7 | 0.1301 |
| 9 | 0.9635 | 0.3427 | 0.8568 | 1.4820 | 0 to 5 | 0.2316 | 6 to 8 | 0.1325 |
| 10 | 1.4364 | 0.3931 | 0.8950 | 1.5487 | 0 to 6 | 0.2412 | 7 to 9 | 0.1917 |
| 11 | 1.5961 | 0.4175 | 0.9068 | 1.5892 | 0 to 7 | 0.2243 | 8 to 10 | 0.1986 |
| 12 | 1.9019 | 0.6112 | 1.0969 | 1.7875 | 0 to 9 | 0.1634 | 10 to 11 | 0.1583 |
| 13 | 2.0688 | 0.6772 | 1.1537 | 1.8650 | 0 to 10 | 0.2042 | 11 to 12 | 0.1462 |
| 14 | 2.3996 | 0.8981 | 1.3728 | 2.0882 | 0 to 12 | 0.1827 | 13 | 0.1843 |
| 15 | 2.1649 | 1.2042 | 1.6808 | 2.3920 | 0 to 14 | 0.2547 | none |  |
| 16 | 2.7140 | 1.3326 | 1.8037 | 2.5273 | 0 to 15 | 0.3735 | none |  |
| 17 | 2.3905 | 1.3546 | 1.5219 | 2.5606 | 0 to 16 | 0.2322 | none |  |
| 18 | 2.7055 | 1.3010 | 1.4285 | 2.5223 | 0 to 17 | 0.1434 | none |  |

For two and three anchors the margin of (39) is smallest for the largest *d*:

| colours | f | r | d = 0 | d = f | least margin |
|---|---|---|---|---|---|
| 21 | 18 | 3 | 5.2968 | 0.2530 | 0.2530 |
| 21 | 19 | 2 | 6.1689 | 0.8505 | 0.8505 |
| 22 | 19 | 3 | 5.2745 | 0.0536 | 0.0536 |
| 22 | 20 | 2 | 6.2030 | 0.6498 | 0.6498 |

The other rows, test by test, with the margin for 21 and for 22 colours:

| r or f | test | 21 colours | 22 colours |
|---|---|---|---|
| f = 0 | all atoms have three centres | 16.8429 | 17.4414 |
| f = 1 | ordinary atoms present | 4.7243 | 4.8007 |
| f = 1 | no ordinary atom | 0.3756 | 0.3099 |
| f = 2 | no ordinary atom | 0.4641 | 0.2603 |
| f = 2 | both colours represented | 3.8378 | 4.0103 |
| f = 2 | one colour, one group | 0.2622 | 0.1892 |
| f = 2 | common centre block | 0.2151 | 0.1541 |
| f = 2 | common pure block, residual | 0.7034 | 0.6676 |
| f = 2 | common pure block, selected | 0.1866 | 0.1162 |
| f = 3 | all colours represented | 1.3241 | 1.3909 |
| f = 3 | two or more empty colours | 0.7189 | 0.5516 |
| f = 3 | one empty, external pair | 0.2744 | 0.1196 |
| f = 3 | one empty, both with one group | 0.6692 | 0.6291 |
| f = 3 | one empty, one with one group | 0.3794 | 0.2741 |
| f = 3 | one empty, one not multiple | 0.3864 | 0.2551 |
| f = 3 | one empty, a directed edge | 0.3468 | 0.2411 |
| f = 3 | one empty, no edge | 0.2434 | 0.1486 |
| r = 1 | centreless mass at most 3/5 | 0.1897 | 0.7057 |
| r = 1 | centreless mass 3/5 to 6/5 | 3.5485 | 4.3729 |
| r = 1 | centreless mass 6/5 to 3 | 2.4818 | 2.9965 |
| r = 1 | score of a representative | 0.0533 | 0.0533 |
| r = 1 | final sum | 5.4644 | 2.1913 |
| r = 0 | centreless mass above 3 | 16.1031 | 3.9252 |
| r = 0 | an atom of small index | 0.2000 | 0.2809 |
| r = 0 | no representative | 1.2231 | 0.1339 |
| r = 0 | some representative | 5.7961 | 4.9399 |

The second value of *τ* in the last row of each case is the one used with (F).

## 14. Conclusion

The rows $f = 0, \dots, q + 1$ cover every number of anchors. In each row a strict model for $q + 1$ colours leads to a contradiction, for *q* = 20 and for *q* = 21. So the largest mass of a model with *k* colours is at most $2(k - 1)$ for *k* = 21 and *k* = 22. By (A) it is at least that number, and the leading coefficient is $k - 1$ for even cycles and for paths. This proves the theorem, given the quoted results of Section 2.

The proof does not extend to 23 colours as it stands (for 23 and 24 colours see [proof-cycles-twenty-three-colours.md](proof-cycles-twenty-three-colours.md)), and it gives no information about the error terms.
