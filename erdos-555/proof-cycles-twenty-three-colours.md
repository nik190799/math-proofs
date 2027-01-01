# Twenty-three and twenty-four colours: Ramsey numbers of long even cycles and paths

**Theorem.** Let *k* be 23 or 24. As n and m tend to infinity,

$$R_k(C_{2n}) = 2(k-1)n + o(n), \qquad R_k(P_m) = (k-1)m + o(m).$$

This page builds on a text by C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026 and called QLY below. That text is not peer reviewed. The theorem depends on it: an error in one of the results quoted in Section 2 would break the proof. QLY proves that the leading coefficient for *k* colours is $k-1$ when $5 \le k \le 19$, and that it is at least $k-1$ and less than $k - 1 + .060$ when $20 \le k \le 38$. The cases of 20, 21 and 22 colours are on the pages [Twenty colours](proof-cycles-twenty-colours.md), called P20, and [Twenty-one and twenty-two colours](proof-cycles-twenty-one-colours.md) with its second part [the cases](proof-cycles-twenty-one-colours-cases.md), together called P21. They depend on QLY as well. The finite model, the reduction to it, the weighted trace method and most of the lemmas used here are due to QLY, and the source is named at each step that follows others.

New here, compared with QLY, P20 and P21, are only the following points.

- Lemma T of P21 is proved also for models without anchors (Section 3). It takes the place of QLY Proposition 21.1 in that case.
- An extension of the group saving of QLY 24.2 to colours with one representative and to atoms of index 3, 4 and 5, and the prices that result from it (Lemma D and Section 4).
- Lemma 9, one weighted count for the case that every free colour contains ordinary atoms. It combines the counts of QLY 9.1 and 24.4 and adds the labels that lie inside inactive colours. It replaces Lemmas 5, 5A and 6 of P21.
- Two refinements of the payment lemma of P20 and P21: charges in place of excluded blocks for colours with two groups, and a division by the mass of the atoms that have two centres and a Q role (Section 6).
- Small changes in the cases of few anchors, and the constants for 23 and 24 colours with the exact computation (second part).

Worked out with the help of an AI assistant. No human expert has read this proof.

The proof has two parts. This page contains the model, the quoted results and the new lemmas. The second page, [Twenty-three and twenty-four colours: the cases](proof-cycles-twenty-three-colours-cases.md), goes through the numbers of anchors and contains the tables and the program. Both parts treat 23 and 24 colours together.

Contents of this page: 1 the model; 2 what is quoted; 3 the weighted inequality without anchors; 4 savings of a group and prices; 5 the weighted count; 6 payments. On the second page: 7 at most two free colours; 8 three free colours; 9 four and more free colours; 10 two or three anchors; 11 one anchor; 12 no anchor; 13 tables and program; 14 conclusion.

## 1. The model

The definitions are those of QLY and are repeated from P21, Section 1. Let *k* be the number of colours and $q = k - 1$, so *q* is 22 or 23. A model is a finite set of atoms *x* with masses $u_x > 0$. Every colour comes with a partition of the atoms into blocks, and in its block an atom is a centre, a Q or a leaf, with charge 2, 1 or 0. Centre and Q roles are called positive. For a block *B* let $s_B, t_B, i_B$ be the masses of its centres, Qs and leaves. The capacity rule is $2s_B + t_B \le 2$; a block is tight if equality holds. Two atoms meet in a colour if they are in the same block and their charges there add up to at least 2. Every pair of atoms, and every atom with itself, must meet in some colour. Atoms that do not meet in a colour miss each other there. A block together with its colour is called a label; an atom uses a label if it is a Q there.

The total mass is written $N = 2q + \xi$. A model with *ξ* > 0 is called strict. For an atom *x* let *m* be the number of its centre roles, $\ell$ the number of its Q roles and $j = m + \ell - 1$, called the index of *x*. Let $D_{xy}$ be the number of colours in which *x*, *y* meet, minus one, so $D_{xx} = j$. Write $\rho_x = \sum_{y \ne x} D_{xy} u_y$. Let $\eta_x$ be the sum of $1 - s_B$ over the blocks where *x* is a leaf and of $2 - s_B - t_B$ over the blocks where *x* is a Q. The terms of $\eta_x$ are called shortfalls. Put $e_x = \rho_x + \eta_x \ge 0$.

A block without a centre is called pure if all its atoms are Qs. A block with a centre is a centre block; its mass is written $2 + h_B$, and $d_B = 1 - s_B$. By capacity $t_B \le 2d_B$, and the mass of all centres in a block is at most 1.

An anchor is an atom with *m* = 1, $\ell = 0$. Let *r* be the number of anchors and $f = q + 1 - r$. The anchor of colour *α* is $U_\alpha$, with block $P_\alpha$ and mass $1 - \delta_\alpha$, and $\delta = \sum \delta_\alpha$. Colours with an anchor are anchored, the other *f* colours are free. Let *R* be the set of all other atoms, the nonanchors. Their mass is

$$u(R) = n_0 + \delta + \xi, \qquad n_0 = q + f - 1.$$

A nonanchor using the label of an anchor block is called a user. A nonanchor with *m* = 1 that is not a user is ordinary. The ordinary atoms with centre colour *i* are split into groups by their centre block. An ordinary atom with *j* = 1 is a representative; it has exactly one label. A colour is active if a representative has its centre there, and inactive otherwise. An atom with two centres and no Q role at all is a bare double. A free colour is empty if it has no ordinary atom and represented otherwise.

Throughout $0 < \tau < 1$, $z = \tau^2$ and

$$B(f) = (1 + 2\tau - 2z)(f - 1) - q(1 - \tau)^2 .$$

For real *x* write $x^{+} = \max(x, 0)$.

## 2. What is quoted

Formulas (1) to (43) are those of P21, and the numbering is continued here from (44). Lemmas with a number up to 8 and Lemmas T, P and H are those of P21.

### 2.1 From QLY

We use the results (A) to (F) of QLY exactly as they are listed in P21, Section 2. Result (G) listed there is not used. They hold for the following numbers of colours.

- (A) is stated for every number of colours at least 2. By it the theorem says that no strict model exists for *q* = 22 and for *q* = 23.
- (B), (E) and (F) are stated for *q* ≥ 4. We always work with a strict model chosen as in (B).
- (C) consists of identities without a condition on *q*. We need most often that for every atom, with the sum over the blocks where *x* is a centre,

$$\sum_{B} h_B = q - 2 - j + j u_x + \xi + e_x, \qquad (1)$$

and that every centre block has $h_B \ge \xi$. So a representative of colour *i* has a centre block of mass more than $q - 1 + \xi$, and an ordinary atom of index *j* has one of mass more than $q - j + \xi$.

- (D) is stated for strict models chosen as in (B), for *q* ≥ 4. In particular, for every *r*: two ordinary atoms with the same centre colour in different groups use a common label in a free colour; two atoms with a single centre in the same colour never have the same set of labels; all representatives of an active colour are in one group. This group is the main group and its block the main block $M_i$ of colour *i*; the other groups of colour *i* and their atoms are called outside groups and outside atoms. An atom uses the label of at most one anchor block. If *r* ≥ 3, every atom has a centre. A nonanchor with one centre has it in a free colour, and an atom with two centres has at least one of them in a free colour. Users have total mass at most $2\delta$.

So an outside atom of an active colour uses the label of every representative of that colour, and distinct representatives of a colour have distinct labels.

### 2.2 From P21 and P20

The following statements are quoted with their proofs. In each case we say why they hold for *q* = 22 and *q* = 23; in P21 they are written for *q* = 20 and 21.

- **Lemma T, (T1) to (T5), for *r* ≥ 1, and (22), (23), (H1), (H2), (H3)** (P21, Section 3). The proof uses *q* only through the inequalities $q/(q-3) < 6/5$, $\tfrac12(q - 5 - \delta) > 1$, $2q - 7 > 2z$ and, for (23), $\tfrac12(q - 6 + m - \delta) \ge 6 + \tfrac m2$ for *δ* < 2. All of them hold for *q* ≥ 20.
- **Lemmas 1, 2 and 3** (*r* ≥ 2) and **Lemma 4** (*r* ≥ 3 and $\delta + \xi < 1$), P21, Section 4. In the proofs *q* is arbitrary.
- **Costs, (25), (26), (27), deletion, refinement by the row** (P21, Section 5). Here the sizes that depend on *q* and *τ* are conditions that the program checks for each row; they are listed in Section 4. Deletion needs $q - 6 \ge 14$.
- **Lemma P** (P21, Section 6). The number of colours does not occur in the proof, and the program repeats the numerical check in it.
- **Lemma 7, Lemma 8, (35) and the count of units** (P21, Section 7), for $f \le 9$. Lemma 7 uses that $4(q + 2) > 4q$. Lemma 8 uses that the coefficient of *δ* in (22) is at least 21; here it is at least $2q - 4 - \tfrac12(q + 10) \ge 24$.
- **Lemma H and (39)** (P21, Section 10). They use $3(q - 2) > 2q + 2$ and conditions checked by the program. One number in (39) is replaced; see Section 10.
- **The bound (40)**, which is (20) in P20, Section 11, and a special case of QLY Lemma 11.1. It holds for every mass *T* > .344, for one anchor and for none, and the number of colours does not occur in the proof.
- Some arguments for two and three free colours, quoted in Sections 7 and 8 at the place where they are used.

## 3. The weighted inequality without anchors

### 3.1 Statement

Let *r* = 0. Then $f = q + 1$, all colours are free, *R* is the set of all atoms, *δ* = 0 and there are no users. The notation is that of P21, Section 3.1, which we recall. Merge pure blocks of mass below *z*, so that each colour has at most one of them. All centre blocks and all pure blocks of mass at least *z* are called selected, the other pure blocks residual. A centre block is small if $h_B < 2$ and high if $h_B \ge 2$. A high block is giant if it is the only selected block of its colour, or if its colour has exactly two selected blocks and the other one is small.

For an atom *x* let *k′* be the number of its Q roles in selected blocks and *l* the number of its residual Q roles; among the *k′* roles let *b′* be in small and *e′* in high blocks. Put

$$E(b', l) = \frac{b'}{48} + \frac l2 - \frac{(b'/12 - l/2)^2}{(q + 1 - b')/2 + b'/3}, \qquad b_x = m - 1 + k' - \tfrac{9}{16}e' - E(b', l),$$

$$C_x = (1 - z)m - 2 - 2\tau + 2z - \tfrac z2k' + e', \qquad H_x = \tfrac12(2k' + 1 - q - f + m)^{+} .$$

For *H* ≥ 0 let $F(b, H)$ be the minimum of $v + zb/v$ over *v* > 0, $v \ge H$ if *b* > 0, and $F(b, H) = H$ if *b* ≤ 0. Let

$$\Theta = \sum_{B \text{ high}} \bigl(h_B - 2 + \tfrac32 s_B\bigr)d_B - z\sum_{B \text{ giant}} d_B .$$

**Lemma T without anchors.** Let *r* = 0. Then *ξ* ≤ 2, and there are numbers $h_x^{+} \ge 0$ with the following properties.

(T1) $h_x^{+} \ge \sum_y D_{xy}u_y + \tfrac12\sum_B d_B$, the sum over the centre blocks in which *x* is a centre or a leaf.

(T2) $h_x^{+} \ge H_x - \tfrac12\xi$.

(T3) For any numbers $0 \le \lambda_x \le h_x^{+}$

$$B(q+1) + (2q + 2\tau - 2z + \xi)\xi + \Theta + \sum_{x} V_x u_x \le 0, \qquad (44)$$

where $V_x = C_x + (2 - z)l + F(b_x, \lambda_x)$ if no centre block of *x* is giant, and otherwise

$$V_x = \tfrac12(q - 6 + m + k' - l) + C_x + (2 - z)l - z . \qquad (45)$$

The proof follows P21, Section 3, and through it QLY Sections 5, 6, 18, 21 and 22. Everything that concerned anchors disappears; what has to be looked at anew are colours without a centre block, which do not occur if there is an anchor.

### 3.2 Blocks and rows

All terms on the right of the identity (3) are nonnegative, so $N(2 - \xi) \ge 0$ and *ξ* ≤ 2.

Define the increments and the assigned numbers $a_x$ as in P21, Section 3.2: for a small block add to the matrix *D* the number $\tfrac12$ at each pair of a Q and a leaf and $\tfrac14$ at each pair of a centre and a Q; for a high block add $\tfrac14$ at each pair of a Q and a leaf; call the result $D^{+}$. Assign $(2 - t_B)/2$ to each member of a selected pure block; $(d_B - t_B)^{+}$ to each leaf and $(2d_B - t_B)/4$ to each centre of a small block; $d_B - t_B/2$ to each leaf and $d_B/2$ to each centre of a high block. Put

$$h_x^{+} = \sum_y D_{xy}^{+}u_y + a_x .$$

The inequalities (10), (11) and (12) and $J_B \ge (2 - z)t_B$ for a residual block speak of one block only and were proved there for every block of the kind in question. Insert them in (3) and distribute the terms $-zs_B$, $-\tfrac z2t_B$, $t_B$ and $(2 - z)t_B$ to the atoms. With the number $B_0$ of selected blocks and $\Theta_0 = \sum (h_B - 2 + \tfrac32s_B)d_B$ over the high blocks this gives

$$2N - N\xi \ge zB_0 + \Theta_0 + \sum_x u_xh_x^{+} + \sum_x u_x\bigl((1 - z)m - \tfrac z2k' + e' + (2 - z)l\bigr). \qquad (46)$$

One role of *x* contributes to $h_x^{+}$ through increments and assignments at least the following, as shown in P21 under the heading Rows: $\tfrac12d_B$ for a centre or a leaf in a centre block, and $\tfrac12(2 - s_B - t_B)$ for a Q in a selected block. This proves (T1). A residual Q role has shortfall at most 2. Since the shortfalls add up to $\eta_x$, we get, with the sum over the blocks where *x* is a centre,

$$2h_x^{+} \ge ju_x + e_x + \sum_{B} d_B - 2l . \qquad (47)$$

*Proof of (T2).* By (1) we have $ju_x + e_x = \sum h_B - q + 2 + j - \xi$ with the sum over the blocks where *x* is a centre. Here $\sum h_B \ge 0$. The atom has $j + 1 \le q + 1 = f$ positive roles and $\sum s_B \le m$, so $0 \ge j + 1 - f - 2m + \sum s_B$. Insert this in (47). As $\sum (s_B + d_B) = m$ and $j = m - 1 + k' + l$,

$$2h_x^{+} \ge 2j + 3 - f - q - m - 2l - \xi = 2k' + 1 + m - f - q - \xi .$$

Since $h_x^{+} \ge 0$, this is (T2). ∎

### 3.3 The quadratic form

**Special colours.** Call a colour special if it has only one selected block, or if it has exactly two and one of them is small. All other colours are regular, and $a_{\ast}$ is the number of special colours. In every colour the residual block has mass less than *z* < 1, so there is a selected block. A pure block has mass at most 2. If a colour has only one selected block, this block has mass more than $2q + \xi - 1$; if there are two and one is small, the other has mass more than $2q + \xi - 5$. In both cases the large block is not pure, and it is high. So every special colour contains exactly one giant block *A*, and, more exactly,

$$h_A > 2q - 7 + \xi, \qquad (48)$$

since $4 + z + 2 < 7$.

For a regular colour *i* let $K_i$ be the number of its selected blocks. Then $K_i \ge 2$, and $K_i \ge 3$ if the colour has a small block. Indeed a colour with one selected block is special, and so is a colour with two selected blocks, one of them small. A colour may have only pure blocks; then it has at least *q* selected blocks, because each has mass at most 2, and it is regular.

**The form of one block.** For a vector *y* on all atoms let $R_B(y), Q_B(y), I_B(y)$ be the sums of *y* over the centres, Qs and leaves of *B*, $S_B(y)$ the sum over all of *B* and $s_0$ the sum of all coordinates. Put $c_B = R_B + \tfrac12Q_B$ for a small block, $c_B = R_B + \tfrac14Q_B$ for a high block and $c_B = Q_B$ for a selected pure block. The quadratic form of *D* is the sum over all blocks of $2R_BS_B - R_B^2 + Q_B^2$, minus $s_0^2$. With the increments one block contributes

- $2c_BS_B - c_B^2 + \tfrac12c_BQ_B$ if it is small;
- $2c_BS_B - c_B^2 + \tfrac9{16}Q_B^2$ if it is high;
- $2c_BS_B - c_B^2$ if it is selected and pure, because then $S_B = Q_B$;
- $Q_B^2$ if it is residual.

The first two lines are the computation of P21; for instance in a small block $2c_BS_B - c_B^2 + \tfrac12c_BQ_B = 2R_BS_B - R_B^2 + Q_B^2 + Q_BI_B + \tfrac12R_BQ_B$. In P21 the coordinate of a pure reference block was halved because an anchor had to be given a coordinate. Without anchors this is not necessary.

Let *Y* be a set of atoms, to be chosen below, and let *U* be the part of $D^{+}$ with rows and columns in *Y*. Vectors *v* on *Y* are extended by 0. From the form of *U* subtract $\tfrac9{16}Q_B^2$ for the high and $Q_B^2$ for the residual blocks.

**The subspace.** Consider the vectors *v* for which in each regular colour *i* the numbers $c_B$ of all selected blocks have a common value $r_i$, in each special colour $c_B = 0$ for all selected blocks, and $\sum r_i = 0$ over the regular colours. If colour *i* has $n_i$ selected blocks, these are $n_i - 1$ conditions for a regular and $n_i$ for a special colour, and one more for the sum. There are $q + 1 - a_{\ast}$ regular colours and $\sum n_i = B_0$. So the subspace has codimension at most $B_0 - q + a_{\ast}$, as in (18).

On the subspace a special colour contributes 0 after the subtraction. In a regular colour the sum of $S_B$ over the selected blocks is $s_0$ minus the sum of *v* over the residual block. So it contributes

$$2r_is_0 - K_ir_i^2 + 2r_iZ_i(v), \qquad Z_i(v) = \sum_x Z_i(x)v_x,$$

where $Z_i(x)$ is $\tfrac14$ if *x* is a Q in a small block of colour *i*, $-1$ if *x* is in the residual block, and 0 otherwise. The first terms cancel in the sum over *i*, and for the same reason $Z_i(v)$ may be replaced by $Z_i(v) - \theta$ for any real *θ*. So the whole form is at most

$$\Omega(v) = \min_\theta \sum_{i \text{ regular}} \frac{(Z_i(v) - \theta)^2}{K_i} .$$

Subtract *Ω* as well and let $U^{\prime}$ be the resulting matrix. Then $U - U^{\prime}$ is positive semidefinite, and the form of $U^{\prime}$ is nonpositive on the subspace.

**The diagonal.** The entry of $U^{\prime}$ at *x* is at least $j - l - \tfrac9{16}e' - \Omega(\epsilon_x)$ with the unit vector $\epsilon_x$, and $j - l = m - 1 + k^{\prime}$. By the bounds for $K_i$ and with nonnegative terms added for the special colours,

$$\Omega(\epsilon_x) \le \min_\theta\bigl(\tfrac{b'}3(\tfrac14 - \theta)^2 + \tfrac l2(1 + \theta)^2 + \tfrac12(q + 1 - b' - l)\theta^2\bigr) = E(b', l) .$$

Hence $U_{xx}' \ge b_x$.

### 3.4 The trace and the sum

Let *Y* be the set of the atoms with $b_x > 0$ that are not centred in a giant block, and let *v* be the restriction of *u* to *Y*. All entries of $D^{+}$ are nonnegative, so $`h_x^{+} \ge (Uv)_x`$ for *x* in *Y*. Also $h_x^{+} \ge U_{xx}u_x \ge b_xu_x > 0$. The trace bound (19), which is QLY Lemma 5.1, needs only these facts and the codimension. It gives

$$\sum_{x \in Y} \frac{b_xu_x}{h_x^{+}} \le B_0 - q + a_{\ast} .$$

For *x* in *Y* and $0 \le \lambda_x \le h_x^{+}$ the definition of *F* gives $h_x^{+} \ge F(b_x, \lambda_x) - zb_x/h_x^{+}$. Hence

$$\sum_{x \in Y} u_xh_x^{+} \ge \sum_{x \in Y} u_xF(b_x, \lambda_x) - z(B_0 - q + a_{\ast}) . \qquad (49)$$

If $b_x \le 0$ and *x* is not centred in a giant block, then $h_x^{+} \ge \lambda_x = F(b_x, \lambda_x)$.

*Payment for the special colours.* Let *A* be the giant block of a special colour. We pay $z = zd_A + zs_A$. The part $zd_A$ is taken from $\Theta_0$, which leaves *Θ*. By (48) the term of *A* in *Θ* is still nonnegative. For $zs_A$ let *x* be centred in exactly *g* ≥ 1 giant blocks. By (47), (1) and (48), as all other centre blocks have $h_B \ge \xi$,

$$2h_x^{+} \ge g(2q - 7) - q + 2 + j - 2l = g(2q - 7) - q + 1 + m + k' - l .$$

If each such atom pays $zg$ per unit of mass, then $zs_A$ is paid for every giant block. What remains is $h_x^{+} - zg$, which is smallest for *g* = 1 because $2q - 7 > 2z$. Together with $C_x + (2 - z)l$ it is at least the number (45).

*Sum.* Insert (49) in (46) with these payments. The terms with $B_0$ cancel, and

$$2N - N\xi \ge zq + \Theta + (2 + 2\tau - 2z)N + \sum_x V_xu_x .$$

With $N = 2q + \xi$ we have $2N - N\xi = 4q + 2\xi - 2q\xi - \xi^2$, and

$$zq - 4q + 2q(2 + 2\tau - 2z) = q(4\tau - 3z) = q(1 + 2\tau - 2z) - q(1 - \tau)^2 = B(q + 1) .$$

This is (44). ∎

### 3.5 Consequences

Put $\tilde G_x = C_x + (2 - z)l + F(b_x, H_x)$ and $G_x = \min(1, \tilde G_x)$ as in P21, Section 3.5. By (T2) we may take $\lambda_x = (H_x - \tfrac12\xi)^{+}$ in (44), and this costs at most $\tfrac12\xi$ per unit of mass. Since $\tfrac12N \le q + 1$,

$$B(q+1) + (q - 1)\xi + \Theta + \sum_{x} G_xu_x \le 0 . \qquad (50)$$

This is (22) for *r* = 0. The rules (H1) and (H2) hold with the same proofs: if no centre block of *x* is giant, the number $C_x + (2 - z)l + F(b_x, \max(H_x, \lambda_x))$ may be used for $G_x$ whenever $0 \le \lambda_x \le h_x^{+}$; otherwise (45) may be used, which is at least 3.

## 4. Savings of a group and prices

This section follows P21, Section 5, and through it QLY 23.2, 23.3, 23.4 and 24.2. New are the cases of Lemma D named after its proof and the resulting terms $o_1$ and $o_2$.

### 4.1 Recalled from P21

For an ordinary atom of index *j* let $\psi_j \ge 0$ be the maximum of 0 and of $-\tilde G_x$ over all integers $k', l, b', e' \ge 0$ with $k' + l = j$, $b' + e' \le k^{\prime}$. So its cost, an upper bound for $-G_x$, is at most $\psi_j$ per unit of mass. Put

$$p_1 = \psi_1, \qquad v = \max_{j \ge 2} \psi_j, \qquad w = \max_{j \ge 3} \psi_j .$$

Let *h* be the minimum of 1 and of all $\tilde G_x$ with *m* ≥ 3, and *γ* the minimum of *h* and of all $\tilde G_x$ with *m* = 2, $k' + l \ge 1$. The number called *κ* in P21 is written

$$\kappa_0 = 2q - 8 - \tfrac12(q + f + 1)$$

here; for $f \ge q$ we put $\kappa_0 = q - 9$. In every row the program checks $\tilde G_x \ge -2$ for all index choices with *m* ≥ 1 and for those with *m* = 0 that occur, $\tilde G_x \ge 0$ for *m* ≥ 2, $p_1 \ge v > 0$, $\tau \ge \sqrt2 - 1$ and $\kappa_0 > \max(h, 2v)$. For $1 \le f \le q - 2$ it checks *γ* > 0, and for $3 \le f \le q - 2$ also *h* > *v* and the inequality (27), which gives $\delta + \xi < 1$.

Let *r* ≥ 2, and let $B_i$ be the total cost of the ordinary atoms centred in *i*. Then (25) says

$$B(f) + \kappa_0(\delta + \xi) + \Theta + hZ < \sum_i B_i ,$$

with the mass *Z* of the atoms with at least three centres.

*Deletion.* The cost of every outside atom of an active colour that uses the label of a main block may be deleted, and even then each unit of deleted mass leaves a gain of at least 5. The other outside atoms of active colours are called counted. In P21 deletion is allowed for all ordinary atoms except representatives. Here we use it only for outside atoms of active colours, so the word counted concerns only these.

*Representatives.* A representative of mass *x* saves $((x - \tau)^{+})^2$ in total, and

$$M(a) = \max_{0 \le x \le 1} \bigl(ax - ((x - \tau)^{+})^2\bigr) .$$

### 4.2 The saving of a group

Write $\tau_j = \tau\sqrt j$ and

$$\phi_j(y) = \bigl((y - \tau_j)^{+}\bigr)^2/y, \qquad \sigma_j(L) = L\phi_j(2L) = \tfrac12\bigl((2L - \tau_j)^{+}\bigr)^2 .$$

The function $\phi_j$ increases in *y*.

*Refinement by the row.* Let *x* be ordinary of index *j* ≥ 2 with $2j + 2 \le q + f$, and let $h_x^{+} \ge y$ with $0 < y \le 2$. Then its cost is at most $\psi_j - \phi_j(y)$ per unit of mass. This was shown in P21 for *j* = 2. In general $k' \le j$ and *m* = 1 give $H_x = 0$, and $b_x \le k' \le j$ because $E(b', l) \ge 0$. The difference $F(b, y) - F(b, 0)$ is $((y - \tau\sqrt b)^{+})^2/y$ for *b* > 0 and *y* for *b* ≤ 0. So it is at least $\phi_j(y)$. The saving is at most $\tfrac12(2 - \tau\sqrt2)^2 \le 1$, which is the condition for using it with (H1); atoms centred in giant blocks need no refinement, as explained in P21.

**Lemma D.** Let colour *i* be active, let *G* be an outside group of *i*, and let *L* ≤ 1 be the mass of *G*.

(D1) An atom of *G* with *j* = 2 costs at most $\psi_2 - \phi_2(L)$ per unit.

(D2) If *i* has at least two representatives, an atom of *G* with index *j* ≤ 5 costs at most $\psi_j - \phi_j(2L)$ per unit, provided $q + f \ge 12$.

*Proof.* Let *i* have *n* representatives. Every atom of *G* uses their *n* labels, which are distinct. So two different atoms *y*, *y′* of *G* meet in their centre block and at *n* labels, that is $D_{yy'} \ge n$. Moreover $D_{yy} = j \ge n$, and $j \ge 2$ since all representatives are in the main group. For *n* = 1 all these numbers are at least 1 and (T1) gives $h_y^{+} \ge L$. For *n* ≥ 2 they are at least 2 and $h_y^{+} \ge 2L$. ∎

For *n* ≥ 2, *j* = 2 and a colour with two groups, (D2) is the saving of QLY 24.2, item (ii) for active colours, and P21, Section 5, uses it in the same form. New are (D1) for one representative and (D2) for the indices 3, 4 and 5.

If a group of mass *L* contains atoms of index 2 and others that cost at most *w*, its cost under (D1) is at most the larger of $\psi_2L - L\phi_2(L) = \psi_2L - ((L - \tau_2)^{+})^2$ and $wL$.

### 4.3 Prices

Let *r* ≥ 3, *f* ≥ 3 and (27) hold. Choose in every group of a colour an atom of largest $\psi_j$, in the main group of an active colour a representative. Lemma 4 restricts the lists of the indices $j_1 \le \dots \le j_g$. In an active colour $j_1 = 1$ and all other indices are at least 2; in an inactive colour all are at least 2.

*Inactive colour.* As in P21, let $\pi'(1) = v$, and for *g* ≥ 2 let $\pi'(g)$ be the maximum over the lists of the sum of the largest $X_g$ of the numbers $\psi_{j_1}, \dots, \psi_{j_g}$, where

$$X_g = \min\bigl(g, \max(2, 2q - (g-1)r)\bigr)$$

bounds the mass of the ordinary atoms of the colour by Lemma 2.

*Active colour.* $\pi(1) = p_1$. Let *g* ≥ 2. Let $c_1 \ge c_2$ be the two largest of the numbers $\psi_{j_2}, \dots, \psi_{j_g}$, with $c_2 = 0$ if *g* = 2. Let *a* be the total mass, *x* the largest mass and *n* the number of the representatives, and *Y* the mass of the outside atoms. All outside atoms use the *n* labels, and these are in distinct free colours other than *i*. So $Y \le 2 - x$ and $n \le b_0 = \min(j_2, f - 1)$. The nonanchors centred in the main block have mass at most 1 and cost at most $v + (p_1 - v)a$. Let *L* be the mass of an outside group whose chosen atom has $\psi_j = c_1$. The other outside groups have mass $Y - L$ and cost at most $c_2$ per unit, and $c_2(Y - L) \le c_2(2 - x) - c_2L$.

For later use we compute a little more generally. For real numbers *e* and $y \ge 0$ let $o_1(e, y)$ be the maximum of 0, of $w + e - y$ and of

$$\max_{0 \le L \le 1}\bigl((c_1 + e - y)L - ((L - \tau_2)^{+})^2\bigr)$$

if the chosen atom of this group has index 2, and $(c_1 + e - y)^{+}$ if it has a larger index. Let $o_2(e, y)$ be the maximum of 0 and of

$$\max_{0 \le L \le 1}\bigl((\psi_j + e - y)L - \sigma_j(L)\bigr)$$

over all *j* ≥ 2 with $\psi_j \le c_1$, where $\sigma_j(L)$ is left out for *j* ≥ 6. By Lemma D the cost of the group plus $(e - y)L$ is at most $o_1(e, y)$, and for *n* ≥ 2 at most $o_2(e, y)$.

If *n* = 1, then *x* = *a*, the representative saves $((a - \tau)^{+})^2$, and the colour costs at most

$$v + 2c_2 + M(p_1 - v - c_2) + o_1(0, c_2) .$$

If *n* ≥ 2, then $x \ge a/b_0$, and the cost is at most $v + (p_1 - v)a + c_2(2 - a/b_0) + o_2(0, c_2)$. This is linear in *a*, so it is at most the larger of

$$v + 2c_2 + o_2(0, c_2), \qquad p_1 + \bigl(2 - \tfrac1{b_0}\bigr)c_2 + o_2(0, c_2) .$$

This case occurs only if $b_0 \ge 2$, and for *g* ≥ 3 only if $j_2 \ge 3$, by Lemma 3.

Let $\pi(g)$ be the maximum of these numbers over all lists. Let *P* and *U* be the maxima of $\pi(g)$ and $\pi'(g)$ over $1 \le g \le L$, where now $L = \min(q - 1, 1 + \lfloor (2q-1)/r \rfloor)$ is the bound for the number of groups from Lemma 4. Then an active colour costs at most *P* and an inactive one at most *U*. By (25) this gives the simple test (31) of QLY 24.4: a model with *d* active and $f - d$ inactive colours and no empty colour does not exist if $B(f) > dP + (f - d)U$.

For two colours forming an external pair (P21, Section 6) the cost is at most

$$A = 2v + 2M(p_1 - v), \qquad A_1, \qquad 2U$$

if they are both active, one active and one inactive, or both inactive; here $A_1$ is the number of Lemma P.

## 5. The weighted count

### 5.1 Setting

In this section *r* ≥ 3, $4 \le f \le q - 3$, (27) holds and no free colour is empty. Let $\mathcal A$ be the set of the active colours, *d* their number, $\mathcal I$ the set of the inactive ones and $s = f - d$ their number.

For *i* in $\mathcal A$ let $R_i$ be a representative of largest mass $x_i$ and $D_i$ its label; let $n_i$ be the number and $a_i$ the mass of the representatives, and $Y_i$ the mass of the counted outside atoms. Let *W* be the mass of all deleted atoms; these are outside atoms of active colours. For *k* in $\mathcal I$ let $X_k$ be the mass of all ordinary atoms centred in *k*, whatever labels they use, $g_k$ the number of its groups and $X_k^a$ the mass of group *a*. Let *O* be the mass of the atoms with at least two centres that are neither bare doubles nor users.

Let *E* run through the distinct labels among the $D_i$. Let $J_E$ be the set of all *i* with $D_i = E$, and $c_E$ its size. So the numbers $c_E$ add up to *d*.

An atom counted in *O* has $G_x \ge \gamma$. So (22) gives, exactly as (26) in P21,

$$B(f) + \kappa_0(\delta + \xi) + 5W + \gamma O < \sum_i B_i , \qquad (51)$$

where now $B_i$ contains only the costs that are not deleted.

A nonanchor is called remote if none of its centres is in a main block. The centres in main blocks have mass at most *d*, so the remote atoms have mass at least $n_0 + \delta + \xi - d = q - 1 + s + \delta + \xi$.

### 5.2 Remote bare doubles

Let *y* be a remote bare double. It has a positive role only in its two centre colours, and there it meets exactly the atoms of its block. At least one of these colours is free. This step combines arguments of QLY 8.3, 9.1 and 24.4, which are also in P21, Lemmas 1 and 5; the second bound in (c) and the second statement in (d) are new.

(a) The centre colours are *i* in $\mathcal A$ and an anchored one. By Lemma 1 (i) the block of *y* in colour *i* is the centre block of every ordinary atom of *i*, so it is $M_i$. So there is no remote *y* of this kind.

(b) They are *k* in $\mathcal I$ and an anchored one. By Lemma 1 (i) colour *k* has only one group and *y* is centred in its block. If colour *k* has one group, we call this block $G_k$.

(c) They are *i* and *i′*, both in $\mathcal A$. The atom $R_i$ does not meet *y* in colour *i*, so it is in the block of *y* in colour *i′*, and $R_{i'}$ is in the block of *y* in colour *i*. These blocks are not main blocks. So $R_i$ and $R_{i'}$ meet neither in colour *i* nor in colour *i′*, hence they meet at a common label and $D_i = D_{i'}$. For fixed *i*, *i′* all such *y* are centred in the block of colour *i′* that contains $R_i$, so they have mass at most 1. We claim that all doubles of this kind with both colours in one class $J_E$ of *c* colours have mass at most $\min(\tfrac12c(c-1), c)$.

The first bound follows by adding up over the pairs. For the second, (1) with *m* = 2, *j* = 1 says that the two centre blocks of *y* have total mass $4 + (q - 3 + u_y + \xi + e_y) > q + 1 + \xi$. So one of them has mass more than $\tfrac12(q + 1 + \xi)$. The block $M_i$ has mass more than $q - 1 + \xi$. If colour *i* had two further blocks of mass more than $\tfrac12(q + 1 + \xi)$, the total mass would be more than $2q + 2\xi$. So there is at most one such block $N_i$ besides $M_i$. Each *y* is centred in $N_i$ for one of its two colours *i*. The centres of the at most *c* blocks $N_i$ have mass at most *c*.

(d) They are *i* in $\mathcal A$ and *k* in $\mathcal I$. Since *y* is not in $M_i$, the atom $R_i$ meets *y* only in colour *k*. So $R_i$ is in the block $\beta_{ik}$ of *y* in colour *k*. For fixed *i*, *k* this is one block, and these doubles have mass at most 1. Moreover, every ordinary atom *x* of colour *k* that is centred outside $\beta_{ik}$ uses the label $D_i$. Indeed *x* does not meet *y* in colour *k*, so *x* is in the block of *y* in colour *i*, which is not $M_i$. So *x* and $R_i$ do not meet in colour *i*. They do not meet in colour *k*, since $R_i$ is in $\beta_{ik}$ and *x* is centred elsewhere. In every other colour neither of them is a centre. So they meet at the only label of $R_i$.

If such an *x* exists, then $D_i$ is not in colour *k*, because *x* has its centre there. If no such *x* exists, colour *k* has one group and *y* is centred in $G_k$.

(e) They are *k* and *k′*, both in $\mathcal I$. Leave out the doubles that are centred in $G_k$ or in $G_{k'}$ if that colour has one group. Then the remaining ones have mass at most

$$P_{kk'} = \max\bigl(1, 2 - \tfrac12(X_k + X_{k'})\bigr) \quad \text{if } g_k = g_{k'} = 2,$$

and at most $P_{kk'} = 1$ in all other cases. To see this, note that an ordinary atom *x* of *k* centred outside the block of *y* in colour *k* lies in the block of *y* in colour *k′*. If *k* has one group, all *y* miss a fixed *x* in colour *k*, so all have the same block in colour *k′*. If $g_k \ge 3$, for any two doubles *y*, *y′* of this kind some group is missed by both, so again all have the same block in colour *k′*. In these cases the mass is at most 1, and the same holds with *k* and *k′* exchanged. Let $g_k = 2$ and fix $x_1$, $x_2$ in the two groups. The block of *y* in colour *k′* contains $x_1$ or $x_2$. If $x_1$ and $x_2$ are in one block of colour *k′*, all *y* are centred there and have mass at most 1. Otherwise a *y* whose block contains $x_1$ does not contain $x_2$, so it meets $x_2$ in colour *k* and is centred in the block of its group; the same holds with 1 and 2 exchanged. So all *y* are centred in the two group blocks of *k*, where the centres other than ordinary atoms have mass at most $2 - X_k$. So the mass is at most $\max(1, 2 - X_k)$, and if both colours have two groups also at most $\max(1, 2 - X_{k'})$. The smaller of the two is at most $P_{kk'}$.

### 5.3 The mass

Let $T_{Ek}$ be the mass of the doubles of kind (d) with *i* in $J_E$ that are not centred in $G_k$ for a colour *k* with one group. By (d) $T_{Ek} \le c_E$. If colour *k* in $\mathcal I$ has one group, its ordinary atoms and all bare doubles centred in $G_k$ together have mass at most 1. Put $X_k^{\circ} = 1$ in this case and $X_k^{\circ} = X_k$ if $g_k \ge 2$. The remote atoms are counted or deleted outside atoms, ordinary atoms of inactive colours, bare doubles, atoms counted in *O*, and users. Every atom has a centre, as *r* ≥ 3. So

$$q - 1 + s < \sum_{\mathcal A} Y_i + W + O + \delta + \sum_{\mathcal I} X_k^{\circ} + \sum_E \min\bigl(\tfrac12c_E(c_E - 1), c_E\bigr) + \sum_{E, k} T_{Ek} + \sum_{k < k'} P_{kk'} . \qquad (52)$$

### 5.4 The loads of the labels

The Qs of a label have mass at most 2. The label *E* is used by all $R_i$ with *i* in $J_E$ and by all atoms counted in the $Y_i$ with *i* in $J_E$. Let $L_{Ek}$ be the mass of the ordinary atoms of a colour *k* in $\mathcal I$ that use *E*.

*A second use (QLY 9.1; P21, proof of Lemma 5).* Let $D_i$ be in an active colour *i′*, and let *w* be counted in $Y_i$. Then *w* uses $D_i$, and since *w* is counted, $D_i \ne M_{i'}$. So $R_i$ and $R_{i'}$ do not meet in colour *i′*. The label $D_{i'}$ is not in colour *i′*, where $R_{i'}$ has its centre. So $R_i$ and $R_{i'}$ have no common label, and they meet in $M_i$. Now *w* is centred outside $M_i$ and is at $D_i$ in colour *i′*. So it meets $R_{i'}$ neither in colour *i* nor in colour *i′*, and it uses $D_{i'}$, which is different from $D_i$. Put $\mu_i = 2$ in this case. Put $\mu_i = 1$ if $D_i$ is in a colour of $\mathcal I$. If $D_i$ is in an anchored colour, there is no outside atom in colour *i*, because by (D) the common label of two groups is in a free colour; then $Y_i = 0$, and we put $\mu_i = 1$.

Adding up over all labels *E* we get

$$\sum_{\mathcal A} (x_i + \mu_iY_i) + \sum_{E, k} L_{Ek} \le \sum_E 2 . \qquad (53)$$

*Labels inside an inactive colour.* Let *k* be in $\mathcal I$ and choose in each of its groups an atom, with index $j_a$ in group *a*. We claim that the labels *E* that lie in colour *k* have total Q mass at most

$$\varrho_k + \sum_a (2 - 2X_k^a), \qquad \varrho_k = 2q - \sum_a \max(2, q - j_a) . \qquad (54)$$

*Proof.* If such a label is the block of group *a*, its Q mass is at most $2 - 2X_k^a$ by capacity. The others lie outside the blocks of the groups. By (1) and $h_B \ge \xi$ the block of group *a* has mass at least $\max(2, q - j_a) + \xi$. Since there is at least one group, mass at most $2q + \xi - \sum_a (\max(2, q - j_a) + \xi) \le \varrho_k$ is left outside. ∎

This inequality uses that the blocks of the groups already fill most of an inactive colour with two or more groups. It is used only if its multiplier *η* below is positive.

### 5.5 The inactive colours

Let $0 \le \lambda \le \gamma$ and $\kappa \ge 0$.

**Claim.** For every *k* in $\mathcal I$

$$\sum_E (\lambda T_{Ek} - \kappa L_{Ek}) \le \sum_E (\lambda c_E - \kappa X_k)^{+} + \sum_a \bigl(\lambda(1 - X_k^a) - \kappa(X_k - X_k^a)\bigr)^{+} ,$$

where the last sum is left out if $g_k = 1$. If $c_E = 1$ and *E* lies in colour *k*, the term of *E* in the first sum on the right is left out.

*Proof.* Labels with $T_{Ek} = 0$ contribute nothing positive on the left. Let $T_{Ek} > 0$, and consider the blocks $\beta_{ik}$ with *i* in $J_E$ that occur for the doubles counted in $T_{Ek}$. If one of them is not the block of a group, or if two of them are different, then every ordinary atom of *k* is centred outside one of them, so by (d) it uses *E*, and $L_{Ek} \ge X_k$. With $T_{Ek} \le c_E$ the label contributes at most $(\lambda c_E - \kappa X_k)^{+}$. Otherwise the only block is the block of one group *a*. Then $g_k \ge 2$ by the definition of $T_{Ek}$, and $L_{Ek} \ge X_k - X_k^a$ by (d). The doubles of all labels of this last kind with the same *a* are centred in the block of group *a* and have mass at most $1 - X_k^a$ together. So these labels contribute at most the term of *a* in the last sum. Finally, if $c_E = 1$ and $E = D_i$ lies in colour *k*, then $T_{Ek} = 0$ by the last remark in (d). ∎

### 5.6 The value of a label

Let *η* ≥ 0 be a third multiplier. We multiply (52) by *λ*, (53) by *κ* and, for each *k* in $\mathcal I$, the inequality (54) by *η*, and add everything to (51). In (54) we keep on the left only the labels *E* with $c_E = 1$, and of their Q mass only $x_i + Y_i$. The terms $\lambda(W + O + \delta)$ are smaller than $5W + \gamma O + \kappa_0\delta$, because $\lambda \le \gamma \le h \le 1$ and $\kappa_0 > h$. The inequalities (51) to (54) are four separate facts, each used with a nonnegative multiplier, and a saving is only a better bound for the cost of an atom in (51). So nothing is counted twice.

**One colour at a label.** Let $c_E = 1$, $E = D_i$. The terms that belong to *i* are $2\kappa$ from the right side of (53), the cost of the colour, and $-\kappa'x_i + eY_i$, where

$$(\kappa', e) = (\kappa, \lambda - 2\kappa) \quad \text{or} \quad (\kappa', e) = (\kappa + \eta, \lambda - \kappa - \eta)$$

if *E* is in an active colour or if *E* is in a colour of $\mathcal I$. If *E* is in an anchored colour, then $Y_i = 0$, and the first choice may be used. We claim that these terms are at most $V_2$ in the first and $V_1$ in the second case, where $V_2$ and $V_1$ are $2\kappa$ plus the maximum of $p_1$, of $v + M(p_1 - v - \kappa')$, and, over all lists of an active colour with *g* ≥ 2 groups, of the numbers

$$v + 2y + M(p_1 - v - \kappa' - y) + o_1(e, y),$$

$$v + 2y + o_2(e, y), \qquad p_1 - \tfrac{\kappa'}{b_0} + \bigl(2 - \tfrac1{b_0}\bigr)y + o_2(e, y),$$

with $y = (c_2 + e)^{+}$ if *g* ≥ 3 and *y* = 0 if *g* = 2. The last two numbers are used only if $b_0 \ge 2$ and, for *g* ≥ 3, $j_2 \ge 3$.

*Proof.* This is the computation of Section 4.3 with more terms. Without outside atoms the terms are at most $v + (p_1 - v)a_i - \kappa'x_i$, minus $((a_i - \tau)^{+})^2$ if $n_i = 1$. This gives the first two numbers. Otherwise let *L* be the mass of the most expensive outside group. The other outside atoms cost at most $c_2$ per unit, so together with $eY_i$ they give at most $y(Y_i - L) \le y(2 - x_i) - yL$. The group itself gives its cost plus $eL$. So all outside atoms give at most $y(2 - x_i) + o_1(e, y)$ if $n_i = 1$ and $y(2 - x_i) + o_2(e, y)$ if $n_i \ge 2$. For $n_i = 1$ insert $x_i = a_i$ and use the definition of *M*. For $n_i \ge 2$ insert $x_i \ge a_i/b_0$; the bound is linear in $a_i$, and $a_i = 0$ and $a_i = 1$ give the last two numbers. ∎

**Several colours at a label.** Let $c = c_E \ge 2$. All atoms counted in $Y_i$ with *i* in $J_E$ use *E*, so $\sum_{J_E} (x_i + Y_i) \le 2$. As $\mu_i \ge 1$ whenever $Y_i > 0$, for every $\theta \ge \kappa$

$$2\kappa - \kappa\sum_{J_E} (x_i + \mu_iY_i) \le 2\theta - \theta\sum_{J_E} (x_i + Y_i) .$$

Suppose first that $n_i = 1$ for some *i* in $J_E$. Take $\theta = \max(v + \lambda, \kappa)$. An outside atom costs at most *v*, and with $\lambda - \theta$ it gives nothing positive. So a colour with $n_i = 1$ gives at most $v + M(p_1 - v - \theta)$ and every other colour at most $p_1$. Suppose now that all $n_i \ge 2$, and take $\theta' = \max(w + \lambda, \kappa)$. An outside atom with *j* = 2 exists only if $n_i = 2$, because it uses all labels of representatives, and then by Lemma 3 the colour has only one outside group. If *L* is its mass, then by (D2) the outside atoms of *i* cost at most $wY_i + \zeta$ with

$$\zeta = \max_{0 \le L \le 1}\bigl((v - w)L - \sigma_2(L)\bigr) .$$

The part $(w + \lambda - \theta')Y_i$ is not positive. As $x_i \ge \tfrac12a_i$ for $n_i = 2$, the other atoms of such a colour give at most $v + (p_1 - v)a_i - \tfrac12\theta'a_i \le \max(v, p_1 - \tfrac12\theta')$. If $n_i \ge 3$, every outside atom costs at most *w* and the colour gives at most $p_1$. With the third sum in (52) we have shown: the terms that belong to *E* are at most

$$V(c) = \lambda\min\bigl(\tfrac12c(c - 1), c\bigr) + \max\bigl(V', V^{\prime\prime}\bigr),$$

$$V' = (c - 1)p_1 + v + M(p_1 - v - \theta) + 2\theta, \qquad V^{\prime\prime} = c\max\bigl(p_1, \max(v, p_1 - \tfrac12\theta') + \zeta\bigr) + 2\theta' .$$

### 5.7 The lemma

For a colour *k* of $\mathcal I$ with *g* groups and a list $j_1, \dots, j_g$ of indices, all at least 2 and at most *q* and for *g* ≥ 2 allowed by Lemma 4, and for an integer $0 \le m_k \le X_g$ (with $X_1 = 1$), let

$$K_k = \Sigma_k + \eta\bigl(\varrho_k + 2(g - m_k)\bigr) + \lambda m_k + (g - m_k)(\lambda - \kappa m_k)^{+} \quad \text{if } g \ge 2,$$

$$K_k = \Sigma_k + \eta\bigl(\varrho_k + 2(1 - m_k)\bigr) + \lambda \quad \text{if } g = 1,$$

where $\Sigma_k$ is the sum of the $m_k$ largest of the numbers $\psi_{j_1}, \dots, \psi_{j_g}$. For two colours of $\mathcal I$ let $P_{kk'}$ be $\max(1, 2 - \tfrac12(m_k + m_{k'}))$ if both have two groups, and 1 otherwise.

**Lemma 9 (weighted count).** Let *r* ≥ 3, $4 \le f \le q - 3$ and (27). Let $0 \le \lambda \le \gamma$ and $\kappa, \eta \ge 0$. There is no strict model with *d* active, $s = f - d$ inactive and no empty colour if

$$B(f) + \lambda(q - 1 + s) > \max\bigl(\sum_{\mathcal I} K_k + \lambda\sum_{k < k'} P_{kk'} + \sum_E \bigl(V(E) + \sum_{\mathcal I} (\lambda c_E - \kappa m_k)^{+}\bigr)\bigr). \qquad (55)$$

The maximum is over all choices of a list and a number $m_k$ for each of the *s* inactive colours and over all partitions of *d* into positive integers $c_E$. Here $V(E) = V(c_E)$ if $c_E \ge 2$. For $c_E = 1$ either $V(E) = V_2$, or, if *s* ≥ 1, $V(E) = V_1$ and the term of one colour of $\mathcal I$ is left out in the last sum.

*Proof.* Suppose such a model exists. By Sections 5.3 to 5.6 the number $B(f) + \lambda(q - 1 + s)$ is smaller than the sum of the following terms: the terms of the labels from Section 5.6; the right side of the claim in Section 5.5 for every *k*; the numbers $\lambda P_{kk'}$; and for each *k* in $\mathcal I$ its cost, at most $\sum_a \psi_{j_a}X_k^a$, the number $\lambda X_k^{\circ}$, and *η* times (54). Here $j_a$ is the index of the atom of largest $\psi_j$ in group *a*.

Fix the partition of $\mathcal A$ into the classes $J_E$ and the colour in which each label lies. Then the sum is a convex function of the numbers $X_k^a$: it is built from linear functions, positive parts and maxima of affine functions with nonnegative coefficients. For each *k* these numbers lie in the polytope given by $0 \le X_k^a \le 1$ and $\sum_a X_k^a \le X_g$. Since $X_g$ is an integer, all coordinates of a vertex are 0 or 1. So the maximum is attained where $m_k$ of the numbers $X_k^a$ are 1 and the others 0. There the terms of *k* are at most $K_k$ together with the numbers $(\lambda c_E - \kappa m_k)^{+}$: a group with $X_k^a = 1$ gives nothing in the last sum of the claim, and one with $X_k^a = 0$ gives $(\lambda - \kappa m_k)^{+}$. If a label with $c_E = 1$ lies in a colour of $\mathcal I$, the term of this colour is left out. So the sum is at most the right side of (55), a contradiction. ∎

For *λ* = *κ* = *η* = 0 the lemma is not better than (31). The count of bare doubles for each pair of colours goes back to QLY 24.4, and the count of the labels $D_i$ with the second use to QLY 9.1. New are the forced use of $D_i$ in (d), its combination with the mass count by multipliers, and (54).

## 6. Payments

Let $1 \le f \le 9$, let *g* be an empty colour, and let every other free colour be represented. The notation is that of P21, Section 7. For a centre block *Φ* of colour *g* the set $\mathcal R_\Phi$ consists of the bare doubles centred in *Φ* whose other centre colour is anchored; $\mathcal R$ is the union of these sets. A block *Φ* is good or bad as defined there, and $\beta_g(n)$ is the largest number of bad blocks that (32) allows if colour *g* has at least *n* centre blocks. For $0 < p \le 1 - z$ let

$$\beta(p) = p - 2\tau + 2\tau\sqrt{1 - p},$$

let $\nu(p)$ be the minimum of 1 and of all $\tilde G_x - mp/2$ over the index choices with *m* ≥ 2 other than *m* = 2, $k' = l = 0$, and $\mu_p = \min(\beta(p), \nu(p))$. Only values *p* with $\mu_p > 0$ are used, and the program tries the 40 values for which $\sqrt{1 - p}$ is one of the equally spaced numbers from *τ* to $1 - (1 - \tau)/40$. As noted in P20, the function from which $\beta(p)$ is obtained occurs in QLY (30.3). For a free colour *i* with exactly one group $G_i$ is the block of the group, and *s′* is the number of these colours.

### 6.1 Charges in place of excluded blocks

**Lemma 10.** Let $\mathcal E$ be any set of blocks of colour *g*, called excluded, and let $\mathcal R^{\prime}$ be the part of $\mathcal R$ centred in good blocks that are not excluded. Let *K* be the mass of the bare doubles that have either an anchored centre colour and a free one other than *g*, or centre colours *g* and *i*, both free, with the block of colour *g* not excluded. Then

$$B(f) + \Theta + 15\delta + \beta(p)u(\mathcal R') + \nu(p)O < \sum_i B_i + \tfrac p2K . \qquad (56)$$

*Proof.* This is Lemma 8 of P21 without the condition on $\mathcal E$. In the proof given there an atom is charged at most $\tfrac p2$ per unit for each centre role in colour *g* or in an anchored colour, and for no other role. The condition on $\mathcal E$ was used only to see which bare doubles outside $\mathcal R$ are charged. A bare double with centre colours *g* and *i*, both free, is charged only for its role in *g*, and only if its block there is a good block that is not excluded. A bare double with an anchored centre colour *α* and a free one *i* ≠ *g* is charged only for its role in *α*. So each is charged at most $\tfrac p2$ per unit, and before the charge it contributes at least 0. Bare doubles with two free centre colours other than *g* are not charged. The rest of the proof is unchanged. ∎

### 6.2 The gain by cases of O

Suppose that for integers $U_0$, $K_0$

$$u(\mathcal R') + O + b \ge U_0 - \delta, \qquad (57)$$

where *b* is the number of bad blocks of colour *g*, and that colour *g* has more than $K_0 - O$ centre blocks. Let $\chi(p)$ be a function of *p* such that $\sum B_i + \tfrac p2K \le S + \chi(p)$ with a number *S* that does not depend on *p*. Put

$$\Gamma(U_0, K_0; \chi) = \min_{o \ge 0} \max_p \bigl(\mu_p\max\bigl(o, U_0 - \beta_g((K_0 - o)^{+})\bigr) + (\nu(p) - \mu_p)o - \chi(p)\bigr),$$

the minimum over integers. Then the model is impossible if

$$B(f) + \Gamma(U_0, K_0; \chi) \ge S . \qquad (58)$$

*Proof.* Let *o* be the integer with $o \le O < o + 1$. Then colour *g* has more than $K_0 - o - 1$, so at least $K_0 - o$ centre blocks, and $b \le \beta_g((K_0 - o)^{+})$. So $u(\mathcal R') + O \ge \max(o, U_0 - \beta_g((K_0 - o)^{+})) - \delta$. Since $\beta(p) \ge \mu_p$ and $\nu(p) \ge \mu_p$,

$$\beta(p)u(\mathcal R') + \nu(p)O \ge \mu_p\bigl(u(\mathcal R') + O\bigr) + (\nu(p) - \mu_p)o .$$

Insert this in (56) for the best *p* for this *o*; the term $\mu_p\delta$ is covered by $15\delta$. ∎

The value of *p* may depend on *o*, because *O* is a number that belongs to the model. In P21 the term with $\nu(p) - \mu_p$ was dropped and *p* was the same for all *o*. For $o > U_0$ the expression increases with *o*, so the program goes through $o \le \max(U_0, 0) + 1$.

### 6.3 One empty colour and no external pair

Let $4 \le f \le 9$, let (27) hold and suppose there is no external pair. Then a bare double with two free centre colours other than *g* is centred in the block of a group. We treat the represented colours one by one and say which blocks of colour *g* are excluded.

*One group.* Fix an ordinary atom of *i*. A bare double with centre colours *g* and *i* that is not centred in $G_i$ misses it in colour *i*, so it is centred in the block of *g* that contains this atom. We exclude this block. The ordinary atoms of *i* and the bare doubles centred in $G_i$ have mass at most 1. The former cost at most $p_1$, the latter are charged at most $\tfrac p2$ per unit. So if $\tfrac p2 \le p_1$, which the program checks, cost and charge are together at most $p_1$.

*Two groups.* By Lemma 1 (i) no bare double has centre colours *i* and an anchored one. Suppose first that some bare double *y* with centre colours *g* and *i* is centred in neither of the two blocks of the groups. Then it misses all ordinary atoms of *i* in colour *i*, so its block $\Phi_0$ of colour *g* contains all of them. Every other bare double with these centre colours misses one of them in colour *i*, so it is centred in $\Phi_0$ as well. We exclude $\Phi_0$. There is no charge, and the cost is at most $\max(\pi(2), \pi'(2))$.

Otherwise all bare doubles with centre colours *g* and *i* are centred in the two blocks of the groups. We exclude nothing. In the two blocks the ordinary atoms and the bare doubles have mass at most 2 together, and every unit of bare doubles is charged at most $\tfrac p2$. Cost and charge are together at most the number $\pi_p(2)$ defined as the maximum, over all lists with two groups, of the following numbers, where $v' = \max(v, \tfrac p2)$:

- for an inactive colour $\max(\psi_{j_1}, \tfrac p2) + \max(\psi_{j_2}, \tfrac p2)$;
- for an active colour $v' + M(p_1 - v') + \tfrac p2 + o_1(0, \tfrac p2)$ and, if $b_0 \ge 2$, also $p_1 + \tfrac p2 + o_2(0, \tfrac p2)$.

For an inactive colour this is clear. In an active colour the atoms centred in the main block that are not representatives cost or are charged at most $v^{\prime}$ per unit, so the main block gives at most $v' + (p_1 - v')a$, minus $((a - \tau)^{+})^2$ if there is one representative. If the outside group has mass *L*, its block gives the cost of the group plus $\tfrac p2(1 - L)$, which is at most $\tfrac p2 + o_1(0, \tfrac p2)$ or $\tfrac p2 + o_2(0, \tfrac p2)$ by Section 4.3.

*Three or more groups.* As in P21 all bare doubles with centre colours *g* and *i* are centred in one block of *g*, which we exclude; there is no charge, and the cost is at most $\max(\pi(g_i), \pi'(g_i))$.

Let $n_2$ be the number of the colours with two groups and $n_3$ the number of those with at least three, and let all sums below be over the latter. The ordinary atoms and the bare doubles centred in blocks of groups have mass at most $s' + 2n_2 + \sum g_i$. At most $s' + n_3$ blocks are excluded, and one more for each colour with two groups of the first kind. All other bare doubles are in $\mathcal R$. So by (35), if no colour with two groups is of the first kind, (57) holds with

$$U_0 = n_0 - 2s' - 2n_2 - \sum (g_i + 1), \qquad K_0 = n_0 - 1 - s' - 2n_2 - \sum g_i .$$

For the second number note that the bare doubles centred in *g* have mass more than $n_0 - \delta - O - s' - 2n_2 - \sum g_i$ and *δ* < 1. Each colour of the first kind lowers $U_0$ by 1, and this lowers the expression in the definition of *Γ* by at most $\mu_p$. So the model is impossible if for all numbers *s′* and $g_i$ between 2 and *L* with $s' + n_2 + n_3 = f - 1$

$$B(f) + \max\bigl(\Gamma(U_0, K_0; \chi), -n_2\pi_2\bigr) > s'p_1 + \sum \max\bigl(\pi(g_i), \pi'(g_i)\bigr), \qquad (59)$$

where $\pi_2 = \max(\pi(2), \pi'(2))$ and $\chi(p) = n_2\max(\pi_p(2), \pi_2 + \mu_p)$. The second entry of the maximum is the test (25) without any payment.

### 6.4 One empty colour and an external pair

Let $3 \le f \le 9$, let (27) hold, and let *g* be the only empty colour. Suppose that some of the other $f - 1$ colours form external pairs. There are at most $e = \tfrac12(f - 1)(f - 2)$ external pairs, and by Lemma 1 (ii) the external bare doubles have mass at most *e*. Exclude blocks as in P21, Section 7: for a colour *i* at most $k_i$ blocks, where $k_i = 2$ if $g_i = 2$ and $k_i = 1$ otherwise. This choice of blocks does not use that there is no external pair. Then Lemma 8 of P21 applies with charge at most $\tfrac p2s^{\prime}$. All bare doubles that are neither external nor centred in a block of a group nor centred in an excluded block are in $\mathcal R$. We have $g_i + k_i \le \Lambda = \max(4, L + 1)$ and $g_i \le L$. So (57) holds with

$$U_0 = n_0 - \Lambda(f - 1 - s') - 2s' - e, \qquad K_0 = n_0 - 1 - s' - L(f - 1 - s') - e .$$

Two of the colours form an external pair and cost at most $\max(A, A_1, 2U)$ together. So the model is impossible if for every *s′* from 0 to $f - 1$, with $\chi(p) = \tfrac p2s^{\prime}$,

$$B(f) + \Gamma(U_0, K_0; \chi)^{+} > (f - 3)\max(P, U) + \max(A, A_1, 2U) . \qquad (60)$$

The proof continues on the page [Twenty-three and twenty-four colours: the cases](proof-cycles-twenty-three-colours-cases.md).
