# Twenty colours: Ramsey numbers of long even cycles and paths

**Theorem.** As n and m tend to infinity,

$$R_{20}(C_{2n}) = 38n + o(n), \qquad R_{20}(P_m) = 19m + o(m).$$

This page continues a text by C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026 and called QLY below. QLY proves that the leading coefficient for *k* colours is $k-1$ when $5 \le k \le 19$, and leaves *k* ≥ 20 open. The finite model, the reduction to it and most of the lemmas used here are theirs. That text is not peer reviewed. The theorem above depends on it: an error in one of the results listed in Section 2 would break the proof. New here are only the following points: the constants for *k* = 20 and the exact computation with them (Section 12); a weighted price for each group in the joint count of Section 5, the counts themselves being those of QLY 24.4; the payment lemma for atoms with two centres (Section 6) and its use with two, three and four free colours (Sections 7 and 8); the counts (15) to (18) for 17 free colours (Section 10); and, for one anchor, the atoms with a positive role in every colour (Section 11). Everything else follows QLY, in places step by step, and the source is named at each lemma and case.

Worked out with the help of an AI assistant. No human expert has read this proof.

Contents: 1 the model; 2 what is quoted; 3 structure; 4 costs and prices; 5 joint pricing; 6 the payment lemma; 7 zero, one or two free colours; 8 three or four free colours; 9 five to sixteen; 10 seventeen; 11 eighteen to twenty; 12 table and program; 13 conclusion.

## 1. The model

Fix *k* = 20 colours and put *q* = 19. A model is a finite set of atoms *x* with masses $u_x > 0$. Every colour comes with a partition of the atoms into blocks, and in its block an atom is a centre, a Q or a leaf, with charge 2, 1 or 0. Centre and Q roles are called positive. For a block *B* let $s_B, t_B, n_B$ be the mass of its centres, the mass of its Qs and its total mass. The capacity rule is $2s_B + t_B \le 2$; a block is tight if equality holds. The template of a model consists of its atoms, blocks and roles without the masses. Two atoms meet in a colour if they are in the same block and their charges there add up to at least 2. Such a colour is a contact colour of the pair; atoms that do not meet in a colour miss each other there. Every pair of atoms, and every atom with itself, must meet in some colour; the second is called a self-contact. A block together with its colour is called a label; an atom uses a label if it is a Q there.

The total mass is written $N = 38 + \xi$. A model with *ξ* > 0 is called strict. For an atom *x* let *m* be the number of its centre roles, $\ell$ the number of its Q roles and $j = m + \ell - 1$, called the index of *x*. Let $D_{xy}$ be the number of colours in which *x*, *y* meet, minus one, so $D_{xx} = j$. Write $\rho_x = \sum_{y \ne x} D_{xy} u_y$. Let $\eta_x$ be the sum of $1 - s_B$ over the blocks where *x* is a leaf and of $2 - s_B - t_B$ over the blocks where *x* is a Q; these terms are called shortfalls. Put $e_x = \rho_x + \eta_x \ge 0$.

A block without a centre is called pure if all its atoms are Qs. A block with a centre is a centre block; its mass is written $2 + h_B$, and $d_B = 1 - s_B$. By capacity $t_B \le 2d_B$, and the mass of all centres in a block is at most 1.

An anchor is an atom with *m* = 1, $\ell = 0$. Let *r* be the number of anchors and $f = 20 - r$. The anchor of colour *α* is $U_\alpha$, with block $P_\alpha$, called an anchor block, and mass $1 - \delta_\alpha$, and $\delta = \sum \delta_\alpha$. Colours with an anchor are anchored, the other *f* colours are free. Let *R* be the set of all other atoms, the nonanchors. Their mass is

$$u(R) = n_0 + \delta + \xi, \qquad n_0 = 18 + f.$$

A nonanchor using the label of an anchor block is called a user. A nonanchor with *m* = 1 that is not a user is ordinary. The ordinary atoms with centre colour *i* are split into groups by their centre block. An ordinary atom with *j* = 1 is a representative; it has exactly one label. A colour is active if a representative has its centre there, and inactive otherwise. An atom with two centres and no Q role at all is a bare double.

Throughout $0 < \tau < 1$, $z = \tau^2$ and

$$B(f) = (1 + 2\tau - 2z)(f - 1) - 19(1 - \tau)^2 .$$

For real *x* write $x^{+} = \max(x, 0)$.

## 2. What is quoted from QLY

Numbers refer to QLY, and the stated ranges are theirs with $q = k - 1$. Everything is written for *q* = 19.

**(A) Theorem 1.1 and Example 2.3, every number of colours at least 2.** The limits of $R_k(C_L)/L$ for even *L* and of $R_k(P_m)/m$ exist and are both equal to $c_k$, half the largest mass of a model with *k* colours. Also $c_k \ge k - 1$. (The upper bound for cycles uses a published reduction of Letzter from cycles to connected matchings.) So the theorem says that no strict model exists for 20 colours.

**(B) Choice of the model, Section 3.1, for q at least 4.** If a strict model exists, choose one with as few atoms as possible, then with as few centre roles as possible, then with as few leaves in blocks without centres as possible, and take a vertex of the polytope of masses on its template with the largest total mass. Then the following holds for any two different atoms *x* and *y*: there is a label at which the charge of *x* is larger than that of *y*. Here an atom has charge 0 at every label whose block does not contain it. Every block is pure or a centre block. Every centre block has $h_B \ge \xi$. The number *C* of centre blocks plus tight pure blocks is at least the number *p* of atoms. Small pure blocks of one colour may be merged in pairs, up to the threshold named in (F) to (H); this keeps all roles and all contacts, and all statements here remain true. We always work after this merging.

**(C) Identities of Section 3.2.** For every atom, with the sum over the blocks where *x* is a centre,

$$\sum_{B} h_B = 17 - j + j u_x + \xi + e_x. \qquad (1)$$

If *m* = 0, then either all roles are Q and $19u_x + e_x = 2 - \xi$, or there is exactly one leaf role and $18u_x + e_x = 1 - \xi$. (2)

With $L_{mj} = 1 + (j+2)b + (1-m)(1-b)$ and any real *b* in $[0,1]$, QLY (3.7) with their parameter *λ* = 0 gives

$$N\xi + 2b(C - p) \le \sum_x \bigl(L_{mj} u_x - j u_x^2 - 2b - u_x e_x\bigr) - \sum_{B} d_B h_B, \qquad (3)$$

the last sum over centre blocks. For a model of mass exactly 38, QLY (3.8) gives

$$\tfrac{4}{19}(361 - p) \le \sum_x \bigl((4 - m)u_x - \tfrac{4}{19} - j u_x^2\bigr). \qquad (4)$$

**(D) Anchors, Section 3.3, strict models chosen as in (B).** The anchor block is tight, its only centre is the anchor, $t_{P_\alpha} \le 2\delta_\alpha$, and $h_{P_\alpha} \ge 17 + \xi$. (Lemma 3.1) An atom uses the label of at most one anchor block. If *r* ≥ 3 every atom has a centre. If *r* = 2 every atom without centre is a user. A nonanchor with one centre has it in a free colour. An atom with two centres has at least one of them in a free colour. Two ordinary atoms with the same centre colour in different groups use a common label in a free colour. Two atoms with a single centre in the same colour never have the same set of labels. All representatives of an active colour are in one group; this group is the main group and its block the main block $M_i$ of colour *i*. The other groups of colour *i* and their atoms are called outside groups and outside atoms.

By (D) distinct representatives of a colour have distinct labels, and users have total mass at most $2\delta$.

**(E) Compression, Section 4.1, (4.1), Lemmas 4.2 and 4.3, for q at least 4.** From a model of mass 38 one can pass to a model of mass 38 on some of its atoms, keeping all self-contacts and all contact colours of the remaining pairs, such that (4) holds and

$$361 - p \ge \sum_{B} (\lceil h_B/2 \rceil - 1) \ge 0,$$

with the sum over centre blocks and each term nonnegative. If *p* = 361, the contacts between distinct atoms of the new model are those of an affine plane of order 19, and then no strict model on the same atoms has, for every pair of different atoms, exactly the same contact colours as the model one started from. (In an affine plane of order 19 there are 361 points and 380 lines of 19 points, in 20 classes of disjoint lines; the contact colour of two points is the class of the line through them.) In particular that model was not obtained from a strict model by scaling its masses.

**(F) Proposition 10.1, for q at least 4.** Merge pure blocks of mass below $z/2$. Suppose *r* = 0, *b* ≤ 1 and $b \ge 2(2\tau(\sqrt2 - 1) - 1 + z/4)^{+}$. Put

$$\Psi_m(\ell) = 2 + 2\tau - 2z - (1 - z)m + z\ell/2 - 2\tau\sqrt{(m - 1 + \ell)^{+}} .$$

Then, with the last sum over centre blocks,

$$B(20) + (38 + 2\tau - 2z + \xi)\xi + \tfrac12\bigl(N\xi + 2b(C - p) + \sum_B d_B h_B\bigr) \le \sum_x \Psi_m(\ell) u_x + \tfrac12 \sum_x \bigl(L_{mj} u_x - j u_x^2 - 2b\bigr).$$

(QLY state it for every *r*, with further terms for anchors.)

**(G) Proposition 21.1, for q at least 9.** Merge pure blocks of mass below $z/2$. For a nonanchor let *k′* be the number of its Q roles outside anchor blocks in centre blocks or in pure blocks of mass at least the threshold, and *l* the number of its Q roles in smaller pure blocks. Among the *k′* roles let *e′* be in centre blocks with $h_B + 2s_B \ge 1.19$ and *b′* in other centre blocks. Put

$$E = \tfrac{b'}{32} + 0.49 l - \frac{(b'/8 - 0.7 l)^2}{20 - b'/2}, \qquad b_x = m - 1 + k' - \tfrac{9}{16}e' - E,$$

$$C_x = (1 - z)m - 2 - 2\tau + 2z - \tfrac12(zk' - 1.19e').$$

Let $G_x$ be $C_x + (2 - z/2)l$ or, if $b_x > 0$, alternatively $C_x + 2\tau\sqrt{b_x} + (1.4 - z/2)l$. Let *a* be the number of anchored colours in which every block other than the anchor block is pure of mass below the threshold. Then

$$B(f) + (38 + 2\tau - 2z + \xi)\xi + (38 - a)\delta - 2\sum \delta_\alpha^2 - \delta^2 + (18 - z/2)a + \sum_{x \in R} G_x u_x \le 0 .$$

(QLY have further nonnegative terms on the left. This is their choice 1.19 and .3 of the two free parameters.)

**(H) Proposition 22.1, for q at least 13 and r at least 3.** Merge pure blocks of mass below *z*; all centre blocks and the pure blocks of mass at least *z* are called selected, the other pure blocks residual. A nonanchor centre block is high if $h_B \ge 2$. Let $k', l, b', e'$ be as in (G) with the present threshold and with high blocks instead. Put

$$E = \tfrac{b'}{32} + \tfrac{l}{2} - \frac{(b'/8 - l/2)^2}{10}, \qquad b_x = m - 1 + k' - \tfrac{9}{16}e' - E,$$

$$C_x = (1 - z)m - 2 - 2\tau + 2z - \tfrac{z}{2}k' + e', \qquad H_x = \tfrac12(2k' - 18 - f + m)^{+} .$$

For *H* ≥ 0 let $F(b, H)$ be the minimum of $v + zb/v$ over *v* > 0, $v \ge H$ if *b* > 0, and $F(b, H) = H$ if *b* ≤ 0. Put $\tilde G_x = C_x + (2 - z)l + F(b_x, H_x)$ and $G_x = \min(1, \tilde G_x)$. Then

$$B(f) + (38 + 2\tau - 2z + \xi)\xi + 34\delta - \tfrac12 u(R)(\delta + \xi) + \Theta + \sum_{x \in R} G_x u_x \le 0. \qquad (5)$$

Here *Θ* ≥ 0 is the sum over high blocks of $(h_B - 2 + \tfrac32 s_B)d_B$, less $z d_B$ if the block is the only selected block of a free colour. Such a block is called exceptional.

We also use three facts from the proof.

(H1) Row sums. Let $\bar u$ be *u* with every anchor raised to mass 1. There are numbers $h_x^{+}$ with

$$h_x^{+} \ge \sum_y D_{xy} \bar u_y + \tfrac12 \sum_B d_B ,$$

the last sum over the nonanchor centre blocks in which *x* is a centre or a leaf. (In QLY a leaf receives $\alpha t_B$ from an added matrix and $(d_B - 2\alpha t_B)^{+}$ from an assignment, with *α* equal to 1/2 or 1/4; the sum is at least $d_B/2$. A centre receives exactly $d_B/2$ in both kinds of block.) If no centre block of *x* is exceptional, then in (5) one may replace $G_x$ by $C_x + (2 - z)l + F(b_x, \max(H_x, \lambda_x))$ for any number $0 \le \lambda_x \le h_x^{+}$, at all such atoms together.

(H2) If some centre block of *x* is exceptional, then in (5) one may replace $G_x$ by

$$\tfrac12(17 + m + k' - l - \delta) + C_x + (2 - z)l - z .$$

(QLY have a parameter counting the exceptional blocks at *x*; the value 1 gives the smallest bound.)

(H3) Let $K_i$ be the number of selected blocks of colour *i*. If an ordinary atom with *j* ≤ 2 and $l = e' = 0$ has a Q role in a free colour with $K_i \ge 10$ in which there is a centre block, then *E* may be replaced by $1/160 + (j - 1)/32$ (QLY 22.1 (i)).

**(I) Inequality (18.1), for q at least 9 and r at least 3.** $\delta + \xi/2 \le 19/17$. As also *ξ* ≤ 1, we get $\delta + \xi < 2$ and $u(R) < 20 + f$.

QLY Lemmas 8.1 to 9.1 and 11.1, Lemma 21.2 and Sections 23 and 24 are written for smaller *q* or in sections that assume it. So we do not quote them; what we need is proved again below for *q* = 19. These proofs are adapted from QLY, and a remark at each place says from where.

## 3. Structure

In this section *r* ≥ 2 and *i*, *i′* denote free colours. The model is strict and chosen as in (B). All five lemmas and their proofs follow QLY: Lemma 1 (i) is in the proof of their Lemma 8.3 and Lemma 1 (ii) in 24.4; Lemma 2 is Lemma 8.1; Lemma 3 is Lemma 8.2; Lemma 4 is (24.2); Lemma 5 is Lemma 9.1 with its extension in 24.1.

**Lemma 1 (bare doubles; QLY 8.3 and 24.4).** (i) A bare double with centre colours *i* and an anchored *α* has $U_\alpha$ in its block of colour *i*, and this block is the centre block of every ordinary atom centred in *i*. In particular no such bare double exists if colour *i* has two groups. (ii) Let *y* be a bare double with free centre colours *i*, *i′*, both having ordinary atoms, and call *y* external if neither of its centre blocks is the centre block of an ordinary atom. For fixed *i*, *i′* the external bare doubles have total mass at most 1. If one exists, every ordinary atom centred in *i* and every ordinary atom centred in *i′* use a common label.

*Proof.* (i) The block of *y* in colour *α* is not $P_\alpha$, whose only centre is $U_\alpha$. The anchor is a leaf in every other colour, so it can meet *y* only as a leaf in the block of colour *i*. Let *x* be ordinary, centred in *i* in another block. Then *x* can meet $U_\alpha$ only in $P_\alpha$, where *x* is a leaf because it is not a user. So *x* does not meet *y* in colour *α*, nor in colour *i*, and these are the only positive roles of *y* and *x* has no other centre. This is a contradiction.

(ii) Let *x* be ordinary, centred in *i*. It is not in the block of *y* in colour *i*, so it meets *y* in colour *i′*, in the block *J* of *y*. Hence all external bare doubles of this pair have the same block *J*, whose centres have mass at most 1. An ordinary *x′* centred in *i′* is not centred in *J*, so *x* and *x′* are in different blocks of colour *i′*, and likewise of colour *i*. They can only meet as Qs. ∎

**Lemma 2 (blocks of groups; QLY 8.1).** Let colour *i* have *g* ≥ 2 groups of total mass *X*. Then $(g - 1)r < 38$, and if *X* > 2 then $X + (g - 1)r \le 38$. Moreover *g* ≤ 18.

*Proof.* Let group *a* have mass $x_a$ and block $B_a$ containing $v_a$ anchors, and let $w_a$ be the vector of masses of its members using each label. For a member *x* equation (1) gives $n_{B_a} \ge 19 - j + \xi + \sum_y D_{xy} u_y$, summed over the group. Here $D_{xx} = j$ is the number of labels of *x*, and for two members $D_{xy}$ is at least the number of common labels, since they also meet in $B_a$. A member using a label in an anchored colour meets that anchor only in $B_a$, so $j \le f - 1 + v_a$. Averaging over the group,

$$n_{B_a} \ge r - v_a + \xi + \lvert w_a \rvert^2 / x_a .$$

The blocks are disjoint and $\sum v_a \le r$. So $\sum_a \lvert w_a \rvert^2/x_a \le 38 - (g - 1)(r + \xi)$. The left side is positive, which is the first claim. Members of different groups share a label, so $\langle w_a, w_c \rangle \ge x_a x_c$, and the numbers $\zeta_a = \lvert w_a \rvert/x_a$ satisfy $\zeta_a \zeta_c \ge 1$. If all are at least 1, then $\sum x_a \zeta_a^2 \ge X$. If $\zeta_1 < 1$, put $s = \zeta_1^2$; the sum is at least $x_1 s + (X - x_1)/s$, which is at least *X* since $x_1 \le 1 \le X - x_1$. This gives the second claim. Finally *g* blocks of mass at least $2 + \xi$ fit into $38 + \xi$ only if *g* ≤ 18. ∎

The last argument shows that every colour has at most 18 centre blocks.

**Lemma 3 (two representatives; QLY 8.2).** If colour *i* has two representatives $x_1, x_2$ and an ordinary atom *y* with *j* = 2 centred outside $M_i$, then colour *i* has exactly two centre blocks.

*Proof.* Let $E_a$ be the label of $x_a$. By (D) the labels of *y* are exactly $E_1 \ne E_2$. Let *C* be the centre block of *y* and put $p_M = 19 + \xi - n_{M_i}$, $p_C = 19 + \xi - n_C$. The mass outside both blocks is $p_M + p_C - \xi$. Denote masses by the names of the atoms. At $E_a$ the number $2 - x_a - y$ is the shortfall $2 - s - t$ of the block, which occurs in $\eta_{x_a}$, plus the mass of the other centres and Qs there. Such an atom in $M_i$ meets $x_a$ twice, one in *C* meets *y* once more than in *C* alone, and an atom outside both blocks that occurs at both labels meets *y* twice. Hence

$$4 - x_1 - x_2 - 2y \le e_{x_1} + e_{x_2} + e_y + p_M + p_C - \xi .$$

By (1), $e_{x_a} = 1 - x_a - p_M$ and $e_y = 2 - 2y - p_C$. So $p_M \le -\xi$, that is $n_{M_i} \ge 19 + 2\xi$. Also $n_C > 17 + \xi$ by (1). A third centre block has mass more than 2, and the total would exceed $38 + \xi$. ∎

**Lemma 4 (lists; QLY 24.2).** Let *r* ≥ 3, $\delta + \xi < 1$, and let colour *i* have *g* ≥ 2 groups. Choose one atom in each group and let $j_1 \le \dots \le j_g$ be their indices. Put $\lambda_a = \max(2, 19 - j_a)$ and $\omega_a = (j_a - f + 1)^{+}$. Then

(a) $g \le \min(18, 1 + \lfloor 37/r \rfloor)$ and $\sum \lambda_a < 38$; (b) $\sum \omega_a \le r$; (c) $\sum \max(\lambda_a, \omega_a) \le 38$; (d) for $a \ne c$ the sum of $\omega$ over the other groups is at most $j_a + j_c - 2$.

*Proof.* The first part of (a) is Lemma 2. By (1) block *a* has mass more than $19 - j_a + \xi$, and at least $2 + \xi$. Summing, $\sum \lambda_a + g\xi \le 38 + \xi$, which gives (a). The atom chosen in group *a* uses at least $\omega_a$ labels in anchored colours, and these anchors must be in block *a*. This gives (b). The mass deficits of the anchors add up to at most *δ*, so $\sum \max(\lambda_a, \omega_a) \le 38 + \xi + \delta < 39$, and this sum is an integer. That is (c).

For (d) let *x*, *y* be the chosen atoms, *A*, *A′* their blocks, *E* a common label in a free colour, $p_A = 19 + \xi - n_A$, and similarly $p_{A'}$. Let $\omega'$ be the mass of the anchors outside $A \cup A'$. In *E* the mass $2 - x - y$ is the shortfall $2 - s - t$, which occurs in $\eta_x$, plus the mass of the other centres and Qs. Those in *A* meet *x* twice, those in *A′* meet *y* twice. The others have mass at most $p_A + p_{A'} - \xi - \omega'$, because anchors are leaves in free colours. With $e_x = j_a(1 - x) - p_A$ and the same for *y* this gives

$$\omega' + \xi \le (j_a - 1)(1 - x) + (j_c - 1)(1 - y) \le j_a + j_c - 2 .$$

As $\omega'$ is at least the sum in (d) minus *δ* and *δ* < 1, (d) follows. ∎

**Lemma 5 (all colours active; QLY 9.1 and 24.1).** Let *r* ≥ 3, let all *f* ≥ 3 free colours be active, and let $Y_i$ be the mass of the ordinary atoms centred in *i* outside $M_i$ that use the label of no main block. Let *Z* be the mass of the atoms with at least three centres. Then $\sum Y_i \le \max(2f - 18, f - 4) + \delta + Z$.

*Proof.* For each *i* fix a representative $R_i$ of largest mass $x_i$, with label $D_i$, and put $S = \sum x_i$. Let the number of distinct labels among the $D_i$ be $f - \sigma$. Nonanchors none of whose centres lies in a main block are called remote in this proof. Centres in main blocks have mass at most *f*, so remote atoms have mass at least $18 + \delta + \xi$. At most $Z + 2\delta$ of it belongs to atoms with three centres and to users. The rest are of the following kinds.

A remote ordinary atom centred in *i* uses $D_i$, because it can meet $R_i$ only there.

Let *y* be remote with centre colours *i* and *α*, the second anchored, and not a user. As in Lemma 1, $U_\alpha$ is in the block of *y* in colour *i*, hence not in $M_i$. So $R_i$ meets $U_\alpha$ in $P_\alpha$, where $R_i$ is a leaf. In colours *i* and *α* the atoms *y* and $R_i$ do not meet, so both are Qs at $D_i$.

Let *y* be remote with two free centre colours *i*, *i′* using neither $D_i$ nor $D_{i'}$. It is not in $M_i$ or $M_{i'}$ as a centre. So $R_i$ is in the block of *y* in colour *i′* and $R_{i'}$ is in its block in colour *i*. These blocks are not main blocks of the two colours, so $R_i$ and $R_{i'}$ meet only at a common label, and $D_i = D_{i'}$. For fixed *i*, *i′* all these *y* have the same block of colour *i′*, the one containing $R_i$, so their mass is at most 1. Let *c* run through the numbers of equal labels among the $D_i$, one number for each distinct label. The total of this kind is at most $E = \sum c(c-1)/2$, while $\sigma = \sum (c - 1)$.

Thus remote mass at least $18 - \delta + \xi - Z - E$ uses some $D_i$, with *i* a centre colour of the atom. For an atom *w* counted in $Y_i$ there is a second use. The label $D_i$ is common to $R_i$ and *w*, which lie in different groups, so it is in a free colour *i′*, and it is not $M_{i'}$. Hence $R_{i'}$ can meet $R_i$ only in $M_i$, since $D_{i'}$ is not in colour *i′*. Then *w* does not meet $R_{i'}$ in colour *i* or *i′*, so *w* uses $D_{i'} \ne D_i$. The $f - \sigma$ distinct labels have capacity 2 each, and the $R_i$ use up *S*. Therefore

$$\sum Y_i \le 2(f - \sigma) - S - (18 - \delta + \xi - Z - E), \qquad 2\sum Y_i \le 2(f - \sigma) - S .$$

If all classes have at most 4 elements, then $E \le 2\sigma$ and the first bound gives $2f - 18 + \delta + Z$. Otherwise *σ* ≥ 4 and the second gives $f - 4$. ∎

## 4. Costs and prices

This section follows QLY 23.2, 23.3, 22.1 and 24.2 with *q* = 19. Our (6) and (7) are their (23.3) and (23.4), the bound (8) and the deletion are in 23.3, the function *M* is in 23.4, and the prices are those of 24.2. Test (9) is in 24.1. Only the wider range of *τ* in refinement (ii) is added.

**Costs.** Let *r* ≥ 3 and fix *τ*. For an ordinary atom of index *j* let $\psi_j \ge 0$ be the maximum of 0 and of $-G_x$ over all integers $k', l, b', e' \ge 0$ with $k' + l = j$, $b' + e' \le k'$. Put

$$p_1 = \psi_1, \qquad v = \max_{j \ge 2} \psi_j, \qquad w = \max_{j \ge 3} \psi_j .$$

Let *h* be the minimum of $G_x$ over all index choices with *m* ≥ 3, and *γ* the minimum over these and over *m* = 2, $k' + l \ge 1$. The program checks $G_x \ge -2$ for all index choices with *m* ≥ 1, $G_x \ge 0$ for *m* = 2, $p_1 \ge v > 0$, and with $\kappa = 20 - f/2$ also $\kappa > \max(h, v)$, *γ* > 0 if *f* ≥ 1, and $h > v$ if *f* ≥ 3.

The choice *m* = 1, $k' = l = 0$ belongs to no ordinary atom, but it occurs for a user whose only Q role is in an anchor block. There $b_x = 0$, $H_x = 0$ and $G_x = C_x = -2 + (1 - \tau)^2 > -2$. The program includes this choice in its check of $G_x \ge -2$.

Let $B_i$ be the total cost of the ordinary atoms centred in *i*, that is, the sum of an upper bound for $-G_x$ times $u_x$. Let *X* be the mass of all ordinary atoms, $D_0$ the mass of all bare doubles and *Z* the mass of the atoms with at least three centres. Users have mass at most $2\delta$ and cost at most 2 per unit; those with three centres have $G_x \ge h$. By (I), $\tfrac12 u(R) < (20 + f)/2$. So (5) gives, strictly because *ξ* > 0,

$$B(f) + \kappa(\delta + \xi) + \Theta + hZ < \sum_i B_i, \qquad (6)$$

$$B(f) + (\kappa - \gamma)\delta + \kappa\xi + \Theta + \gamma(n_0 - X - D_0)^{+} < \sum_i B_i . \qquad (7)$$

For (7) note that a nonanchor that is not ordinary, not a bare double and not a user has $G_x \ge \gamma$, and that these atoms have mass at least $n_0 + \delta + \xi - X - D_0 - 2\delta$.

The representatives of one colour have mass at most 1. If *d* is the number of active colours, then $\sum B_i \le v(n_0 + \delta + \xi) + (p_1 - v)d$. For *f* ≥ 3, inserting this in (6) gives $(\kappa - v)(\delta + \xi) < 18v + fp_1 - B(f)$. In every row with $3 \le f \le 17$ the program checks

$$18v + fp_1 - B(f) < \kappa - v, \quad \text{hence } \delta + \xi < 1 . \qquad (8)$$

**Deletion.** Let *f* ≥ 3. By (1) a main block has $h_B > 16$, so it is high and contributes at least $13d_B \ge 6.5t_B$ to *Θ*. We may therefore delete the cost of every ordinary atom that uses the label of a main block and is not a representative; even after this each unit of deleted mass still leaves a gain of more than 5. The ordinary atoms that remain are called counted.

**Two refinements (QLY 22.1).** (i) is (H3). (ii) Let *x* be ordinary with *j* ≤ 2 and $h_x^{+} \ge \lambda > 0$. Then $H_x = 0$, $b_x \le j$, and

$$F(b, \lambda) - F(b, 0) = \bigl((\lambda - \tau\sqrt b)^{+}\bigr)^2/\lambda$$

decreases in *b*. By (H1) the cost bound may be lowered by $((\lambda - \tau\sqrt j)^{+})^2/\lambda$, provided this gain is at most 1; the proviso is there because $G_x$ is capped at 1, and it suffices because all our cost bounds are nonnegative. For *j* = 1 take $\lambda = u_x \le 1$, which is allowed since $D_{xx} = 1$; the gain is at most $(1 - \tau)^2$. For *j* = 2 we take *λ* ≤ 2. QLY assume $\tau \ge .684$ here. This is not needed: the gain is at most $(2 - \tau\sqrt2)^2/2$, and this is at most 1 as soon as $\tau \ge \sqrt2 - 1$.

Atoms centred in an exceptional block need no refinement: (H2) gives them a contribution of at least 4 by (12a) in Section 6, and the amount claimed for an ordinary atom is at most 1. The two refinements can be used together.

So a representative of mass *x* saves $((x - \tau)^{+})^2$ in total. We write

$$M(a) = \max_{0 \le x \le 1} \bigl(ax - ((x - \tau)^{+})^2\bigr),$$

which is 0 for *a* ≤ 0 and is attained at $\min(1, \tau + a/2)$ for *a* > 0.

**Prices.** Let *r* ≥ 3, *f* ≥ 3 and (8) hold. For a colour with *g* groups choose in every group an atom of largest $\psi_j$. In an active colour choose a representative in the main group; then $j_1 = 1$ and all other indices are at least 2, as all representatives are in the main group. In an inactive colour all indices are at least 2. Lemma 4 applies. Let $\pi(g)$ and $\pi'(g)$ be the maxima of the following bounds over all lists allowed by (a) to (d), for an active and for an inactive colour.

*Inactive colour.* $\pi'(1) = v$. For *g* ≥ 2 take the sum of the largest $\min(g, \max(2, 38 - (g-1)r))$ of the numbers $\psi_{j_1}, \dots, \psi_{j_g}$. This is correct, since each group has mass at most 1 and Lemma 2 bounds the total mass.

*Active colour.* $\pi(1) = p_1$. Let *g* ≥ 2. Let $c_1 \ge c_2$ be the two largest of the numbers $\psi_{j_2}, \dots, \psi_{j_g}$, with $c_2 = 0$ if *g* = 2. Let *a* be the total mass, *x* the largest mass and *n* the number of the representatives, and *Y* the mass of the outside groups. Every outside atom shares a label in a free colour with every representative. So it uses all *n* labels of representatives, these are in distinct free colours, $n \le b_0 = \min(j_2, f - 1)$, and $Y \le 2 - x$. The outside groups cost at most $c_1 + (1 - x)c_2$ and the main group at most $v + (p_1 - v)a$.

- If *n* = 1, then $x = a$ and the representative saves $((x - \tau)^{+})^2$. The price is $v + c_1 + c_2 + M(p_1 - v - c_2)$.
- If *n* ≥ 2 and *g* = 2, two members of the outside group meet in their centre block and at two labels at least. So the number in (H1) is at least $2Y$ for each member. Atoms with *j* ≥ 3 cost at most *w*; atoms with *j* = 2 save according to (ii) with $\lambda = 2Y$. The outside cost is at most the larger of $wY$ and $vY - \tfrac12((2Y - \tau\sqrt2)^{+})^2$. The second is largest at $2Y = \tau\sqrt2 + v/2$. The price is $p_1 + \max(w, (v\tau\sqrt2 + v^2/4)/2)$.
- If *n* ≥ 2 and *g* ≥ 3, Lemma 3 excludes $j_2 = 2$. With $x \ge a/b_0$ the cost is at most $v + (p_1 - v)a + c_1 + (1 - a/b_0)c_2$, linear in *a*. The price is the larger of $v + c_1 + c_2$ and $p_1 + c_1 + (1 - 1/b_0)c_2$.

Let *P* and *U* be the maxima of $\pi(g)$ and $\pi'(g)$ over $1 \le g \le L$, where $L = \min(18, 1 + \lfloor 37/r \rfloor)$. An active colour costs at most *P*, an inactive one at most *U*. Deletion only lowers costs.

**All colours active.** Suppose *f* ≥ 3 and $d = f$. After deletion colour *i* costs at most $p_1 + vY_i$. By (6), Lemma 5, $\kappa > v$ and $h > v$ this is impossible if

$$B(f) > fp_1 + v\max(2f - 18, f - 4). \qquad (9)$$

## 5. Joint pricing

This section follows QLY 24.4: the external pairs, the division into three cases, the mass at most 1 for each pair, the bound for $X + D_0$ by the numbers of groups and pairs, and the saving in case (II) are theirs. New is the weight *λ*, which bounds the price and the number of groups of a colour together instead of taking the largest value of each.

**Lemma 6 (after QLY 24.4).** Let $4 \le f \le 16$, let every free colour contain ordinary atoms, and let $d < f$ be the number of active colours, $s = f - d$. For $0 \le \lambda \le \gamma$ put $J(\lambda) = \max_g(\pi(g) + \lambda g)$ and $J'(\lambda) = \max_g(\pi'(g) + \lambda g)$. The model does not exist if each of the following inequalities holds for some *λ* in $[0, \gamma]$, which may be different in the three cases.

(I) If *d* ≥ 2:

$$B(f) + \lambda\bigl(n_0 - \tbinom f2 - 2L\bigr) > (d - 2)J(\lambda) + sJ'(\lambda) + 2v + 2M(p_1 - v).$$

(II) If *d* ≥ 1:

$$B(f) + \lambda\bigl(n_0 - \tbinom f2 + \tbinom d2 - 2L\bigr) > (d - 1)J(\lambda) + (s - 1)J'(\lambda) + p_1 + 2v - \min\bigl(p_1 - v, \tfrac{v}{f - 2}\bigr).$$

(III) In all cases:

$$B(f) + \lambda\bigl(n_0 - \tbinom s2\bigr) > dJ(\lambda) + sJ'(\lambda).$$

*Proof.* Let $g_i$ be the number of groups of colour *i* and let *E* be the number of pairs of colours having an external bare double. An ordinary group and the bare doubles centred in its block have mass at most 1 together. By Lemma 1 every other bare double is external, with mass at most 1 for each pair. So $X + D_0 \le \sum g_i + E$. As $\gamma y^{+} \ge \lambda y$ for all real *y*, (7) gives

$$B(f) + \lambda(n_0 - E) < \sum_i (B_i + \lambda g_i). \qquad (10)$$

A colour outside the pair considered below contributes at most $J(\lambda)$ or $J'(\lambda)$ on the right.

Case (I): there is an external pair of two active colours *i*, *i′*. A representative has only one label, so Lemma 1 (ii) gives one label that every ordinary atom centred in *i* or *i′* uses. Their mass is at most 2, and by (D) each colour has one representative. The two colours cost at most $2v + 2M(p_1 - v)$. They have at most $2L$ groups, and $E \le \tbinom f2$.

Case (II): there is no such pair, but an external pair of an active colour *i* and an inactive colour *i′*. Then $E \le \tbinom f2 - \tbinom d2$. Every ordinary atom of *i′* uses the label of every representative of *i*. Let *x* be the largest mass and *n* the number of the representatives of *i*, let *a* be their total mass, and let *y* be the mass of the ordinary atoms of *i′* and of the outside atoms of *i* together. All of them use the label of the heaviest representative, so $y \le 2 - x$. If *y* ≤ 1, the two colours cost at most $p_1 + v$. Let *y* > 1. Suppose first that colour *i* has an outside atom. It uses each of the *n* labels, so these are in distinct free colours, not *i*, and not *i′* because atoms centred in *i′* use them. If *i* has no outside atoms, then *i′* has two groups. All its ordinary atoms use the *n* labels; if one of them were in an anchored colour, that anchor would have to be in two different blocks of colour *i′*. So again $n \le f - 2$. The cost is at most

$$p_1 - (p_1 - v)(1 - a) + v\bigl(2 - \tfrac{a}{f - 2}\bigr) \le p_1 + 2v - \min\bigl(p_1 - v, \tfrac{v}{f - 2}\bigr).$$

The last bound also covers *y* ≤ 1.

Case (III): no external pair contains an active colour. Then $E \le \tbinom s2$.

In each case (10) contradicts the assumed inequality. ∎

For *λ* = 0 and without looking at pairs, (6) gives the simple test of QLY 24.4

$$B(f) > dP + sU. \qquad (11)$$

## 6. The payment lemma

In Sections 22 to 24 QLY give a bare double only $G_x \ge 0$. This section extracts a positive amount from most of them. The form of this amount, the function $\varphi$ below, is not new: QLY (30.3) has it in another inequality, and QLY 30.4 also counts repeated contacts between doubles with a common centre block. New are Lemmas 7 and 8, that is, the bound for the rows by good blocks, the number of bad blocks, and the distribution of the loss. Assume *r* ≥ 3 and *f* ≥ 2. Let *g* be a free colour without ordinary atoms, and assume that no bare double has one anchored centre colour and a free centre colour different from *g*.

For a centre block *Φ* of colour *g* let $\mathcal R_\Phi$ be the set of bare doubles centred in *Φ* whose other centre colour is anchored. Let $r_\Phi$ be its mass and $A_\Phi$ the set of these anchored colours. For each *α* in $A_\Phi$ the anchor $U_\alpha$ is a leaf of *Φ*, by Lemma 1 (i). Call *Φ* bad if $A_\Phi$ has exactly one element *α* and $\mathcal R_\Phi$ has centres in at least two blocks of colour *α*. Otherwise *Φ* is good.

For *y* in $\mathcal R_\Phi$ and *α* in $A_\Phi$ let $C_\alpha(y)$ be the block of *y* in colour *α*. Let $c(y)$ be the mass of the atoms centred in *Φ* but not in $\mathcal R_\Phi$, plus the sum, over all *α* in $A_\Phi$ with $C_\alpha(y) \ne P_\alpha$, of the mass of the atoms centred in $C_\alpha(y)$ but not in $\mathcal R_\Phi$.

**Lemma 7.** (i) If *Φ* is good, then $h_y^{+} \ge 1 - c(y)/2$ for every *y* in $\mathcal R_\Phi$. (ii) Colour *g* has at most 3 bad blocks.

*Proof.* (i) Suppose first that *y* is in $P_\alpha$ for some *α* in $A_\Phi$. Then *y* meets $U_\alpha$ in $P_\alpha$ and in *Φ*, so $D_{yU_\alpha} \ge 1$, and since $\bar u$ is 1 at the anchor, $h_y^{+} \ge 1$.

Otherwise every $C_\alpha(y)$ with *α* in $A_\Phi$ is a nonanchor centre block: *y* has no Q role, so it lies in no pure block. Let $v_\alpha$ be the mass of the members of $\mathcal R_\Phi$ that are centred in $C_\alpha(y)$ in colour *α*. Each such member other than *y* meets *y* in *Φ* and in $C_\alpha(y)$, and $D_{yy} = 1$. Members belonging to different *α* are different atoms. So the first sum in (H1) is at least $\sum v_\alpha$. The second sum contains *Φ* and all the $C_\alpha(y)$. The centres of *Φ* have mass $r_\Phi$ plus a part of $c(y)$, those of $C_\alpha(y)$ have mass $v_\alpha$ plus a part of $c(y)$, and the parts add up to $c(y)$. Therefore

$$h_y^{+} \ge \sum_\alpha v_\alpha + \tfrac12(1 - r_\Phi) + \tfrac12\sum_\alpha (1 - v_\alpha) - \tfrac12 c(y) = \tfrac12(1 - r_\Phi) + \tfrac12\sum_\alpha (1 + v_\alpha) - \tfrac12c(y).$$

If $A_\Phi$ has two elements or more, the first two terms add up to at least 1. If it has one element, then $v_\alpha = r_\Phi$ because *Φ* is good, and they add up to exactly 1.

(ii) Let *Φ* be bad, and let $y_1, y_2$ in $\mathcal R_\Phi$ be centred in different blocks $A_1, A_2$ of colour *α*. By (1), $n_{A_1} + n_\Phi > 20 + \xi$, and the same holds for $A_2$. Also $n_{P_\alpha} \ge 19 + \xi$. The three blocks of colour *α* are disjoint, so $2(20 + \xi - n_\Phi) + 19 + \xi < 38 + \xi$, that is $n_\Phi > 21/2 + \xi$. Four bad blocks would have mass more than $42 + 4\xi$. ∎

**From rows to payments.** For a bare double $k' = l = 0$, so $b_x = 1$, $H_x = 0$, $C_x = -2\tau$. If it is not centred in an exceptional block, (H1) allows us to use

$$\varphi(\lambda) = F(1, \lambda) - 2\tau = \bigl((\lambda - \tau)^{+}\bigr)^2/\lambda, \qquad 0 \le \lambda \le h_x^{+},$$

which is increasing and convex. For $0 < p \le 1 - z$ its tangent of slope *p* touches at $\tau/\sqrt{1 - p} \le 1$, and this gives

$$\varphi(\lambda) \ge \beta(p) - p(1 - \lambda), \qquad \beta(p) = p - 2\tau + 2\tau\sqrt{1 - p}. \qquad (12)$$

Let $\nu(p)$ be the minimum of 1 and of all $\tilde G_x - mp/2$ over the index choices with *m* ≥ 2 other than *m* = 2, $k' = l = 0$.

Let $\mathcal R$ be the union of the $\mathcal R_\Phi$. Let $\mathcal R'$ be the part of $\mathcal R$ centred in good blocks of colour *g* in which no bare double with two free centre colours is centred. Let *O* be the mass of the atoms with *m* ≥ 2 that are neither bare doubles nor users.

**Exceptional blocks.** Let *r* ≥ 3. (i) An exceptional block is a centre block of mass more than $37 + \xi$, so it is high. (ii) If some centre block of *x* is exceptional, then for $0 < p \le 1 - z$ the value allowed by (H2) is at least

$$4 + mp/2. \qquad (12a)$$

*Proof.* (i) In a free colour every anchor is a leaf, and pure blocks have no leaves. So the colour has a centre block, and if only one block is selected, it is this one. The other blocks of the colour are residual. After the merging there is at most one of them, and its mass is less than $z < 1$. (ii) The value in (H2) is

$$\tfrac12(17 + m - \delta) - 2 - (z + 2\tau - 2z) + (1 - z)m + \tfrac12(1 - z)k' + (\tfrac32 - z)l + e' .$$

Here *δ* < 2 and $z + 2\tau - 2z = 1 - (1 - \tau)^2 \le 1$, and the terms with $k'$, *l* and $e'$ are not negative. So the value is at least $\tfrac12(15 + m) - 3 + (1 - z)m \ge 4 + mp/2$. ∎

**Lemma 8 (payment).** Let $0 < p \le 1 - z$ with $\beta(p) > 0$ and $\nu(p) > 0$. If $B_i$ is the total cost of the ordinary atoms centred in *i*, computed with any of the refinements above, then

$$B(f) + \Theta + 15\delta + \beta(p)u(\mathcal R') + \nu(p)O < \sum_i B_i .$$

*Proof.* Use (5) with the values allowed by (H1) and (H2). By Lemma 7 and (12) each *y* in $\mathcal R'$ that is not centred in an exceptional block contributes at least $\beta(p) - \tfrac p2 c(y)$ per unit mass. We distribute the loss $\tfrac p2\sum u_y c(y)$ over the atoms counted in $c(y)$. An atom *x* centred in *Φ* is charged for this role only by $\mathcal R_\Phi$, so by at most $p/2$ per unit of its mass. An atom *x* centred in a block *C* of the anchored colour *α* is charged for this role only by some $\mathcal R_\Phi$ with $U_\alpha$ in *Φ*. There is only one such block *Φ* of colour *g*, so again the charge is at most $p/2$. Hence an atom with *m* centres is charged at most $mp/2$ per unit, and only for centre roles in *g* or in anchored colours.

Which atoms are charged? No atom of $\mathcal R$: if it is centred in *Φ* it belongs to $\mathcal R_\Phi$; if it is centred in $C_\alpha(y)$ with *y* in $\mathcal R_\Phi$, then $U_\alpha$ is in its block of colour *g* and in *Φ*, so it belongs to $\mathcal R_\Phi$. No bare double with two free centre colours, by the choice of $\mathcal R'$. No other bare double exists, by assumption and by (D). No ordinary atom, since *g* has none and ordinary atoms are centred in free colours. No anchor, since $P_\alpha$ is never one of the blocks used. So only users and the atoms counted in *O* are charged. The latter contribute at least $\nu(p)$ each after the charge.

An atom centred in an exceptional block contributes, by (12a), at least 4 per unit after a charge of at most $mp/2$. This is more than all the amounts claimed. Indeed $\beta(p) \le p < 1$ and $\nu(p) \le 1$. For an ordinary atom the amount claimed is the negative of its cost bound. That bound is a number at least 0, lowered by at most 1 in refinement (ii); so the amount is at most 1. In Section 7 (b) we use cost bounds $\psi_j'$ that may be negative, and there we show that the amount is less than 3. Uncharged bare doubles outside $\mathcal R'$ contribute at least 0.

Users have mass at most $2\delta$. A user contributes at least $-2 - p \ge -3$ after the charge: this is clear for *m* = 1, for *m* ≥ 2 it is at least $\nu(p)$ or, for the index choice *m* = 2, $k' = l = 0$, at least $-p$. So users cost at most $6\delta$. In (5) the coefficient of *δ* is at least $34 - (20 + f)/2 \ge 22$ for *f* ≤ 4, the only case we use, and the coefficient of *ξ* is positive. ∎

Counting mass: *X*, all bare doubles, *O* and the users make up $u(R) = n_0 + \delta + \xi$, so

$$O + D_0 + X > n_0 - \delta . \qquad (13)$$

In each application at most one unit of payment is used per unit of mass and at most two such counts occur, so the terms lost to *δ* in (13) are covered by $15\delta$. We then write $\mu = \max_p \min(\beta(p), \nu(p))$, the maximum over the 40 equally spaced values of $\sqrt{1-p}$ from *τ* to $1 - (1 - \tau)/40$. If $u(\mathcal R') + O \ge M_0 - \delta$, then Lemma 8 gives

$$B(f) + \Theta + \mu M_0 < \sum_i B_i. \qquad (14)$$

## 7. Zero, one or two free colours

The division into cases and the counts of $X + D_0$ follow QLY 23.4. New is the use of Section 6 in the two subcases (a) with $D_0 > 9$ and (b) with *E* selected; the bound for $d_\alpha$ in (b) and the sum over the anchored colours are again from QLY 23.4.

**f = 0** (QLY 23.4). A nonanchor has no centre in a free colour, so by (D) it has at least three centres. Then (6) requires $B(0) + 18h < 0$. The program finds this number to be positive.

**f = 1** (QLY 23.4). Two groups would need a common label in another free colour, so there is at most one group. If it exists, Lemma 1 gives $X + D_0 \le 1$, and (7) requires $B(1) + 18\gamma < p_1$. Suppose there is no ordinary atom. By (D) the nonanchors with at most two centres are then centred in the free colour, which has at most 18 centre blocks, so their mass is at most 18. So *Z* ≥ 1 and (6) requires $B(1) + h < 0$. Both fail.

**f = 2** (QLY 23.4, except for the payments). Here *r* = 18, $n_0 = 20$. Call the free colours *g* and *i*. In a colour with two or more groups all ordinary atoms share one label in the other free colour, since an atom has only one label per colour. So its ordinary mass is at most 2 and its cost at most $p_1 + v$; this also bounds the cost of a colour with one group.

*No ordinary atom.* (6) requires $B(2) < 0$.

*Both colours have ordinary atoms.* We claim $X + D_0 \le 4$. If both colours have one group, ordinary atoms and bare doubles centred in the blocks of the two groups have mass at most 2, and by Lemma 1 the others are external with mass at most 1. Suppose *i* has two groups, with common label *E* in *g*. By Lemma 1 no bare double is centred in *i* and an anchored colour. A bare double centred in *i* and *g* misses the atoms of some group of *i* in colour *i*, so it is centred in *E*; such atoms have mass at most $1 - X_i/2$. If *g* has one group, the bare doubles centred in *g* and an anchored colour are in the block of this group, and $X + D_0 \le X_i + 1 + 1 - X_i/2 \le 3$. If *g* has two groups, $X + D_0 \le X_i + X_g + 1 - X_i/2 \le 4$. So (7) requires $B(2) + 16\gamma < 2(p_1 + v)$.

*Only colour i has ordinary atoms, in one group.* The bare doubles centred in *g* have mass at most 18, those not centred in *g* are centred in the block of the group by Lemma 1. So $X + D_0 \le 19$, and (7) requires $B(2) + \gamma < p_1$.

*Only colour i has ordinary atoms, in several groups.* Let *E* be their common label in *g*. By Lemma 1 every bare double is centred in *g*, and by the argument above those centred in *g* and *i* are centred in *E*. By (D) there is at most one representative, as its label set would be *E* alone. So Section 6 applies.

(a) *E* is a centre block. If $D_0 \le 9$, then $n_0 - X - D_0 \ge 9$ and (7) requires $B(2) + 9\gamma < p_1 + v$. If $D_0 > 9$, colour *g* has at least 10 centre blocks. All ordinary atoms use a label in *g*. Let $p_0$ and $v_0$ be the costs corresponding to $p_1$ and *v* with (H3) used at *j* ≤ 2. The total cost is at most $2v_0 + M(p_0 - v_0)$. Ordinary atoms and centres of *E* together have mass at most $X + 1 - X/2 \le 2$. At most three further blocks of *g* are bad. Hence $u(\mathcal R') + O \ge 20 - 2 - 3 - \delta$, and (14) requires $B(2) + 15\mu < 2v_0 + M(p_0 - v_0)$.

(b) *E* is a pure block. Then no bare double is centred in *g* and *i*, so all of them are in $\mathcal R$, and none of the blocks of *g* is excluded except at most 3 bad ones. If *E* is residual, $X < z$ and (6) requires $B(2) < z\max_j \psi_j$. Let *E* be selected. For an anchored colour *α* let $d_\alpha$ be the mass of the bare doubles centred in *g* and *α*, and $t_\alpha$ the mass of the ordinary atoms using a label in colour *α*. We claim

$$d_\alpha \le 1 - t_\alpha/2 .$$

The doubles counted in $d_\alpha$ are all centred in the block of *g* containing $U_\alpha$, so $d_\alpha \le 1$. If $d_\alpha = 0$, the claim holds as $t_\alpha \le X \le 2$. Let $d_\alpha > 0$ and let *x* be ordinary with a label *E′* in colour *α*. Then $E' \ne P_\alpha$, so $U_\alpha$ is in the centre block of *x*. An ordinary *x′* of another group therefore is in $P_\alpha$, as a leaf. A double *y* counted in $d_\alpha$ meets *x′* neither in *α* nor at the pure block *E*, so *y* is a leaf in the centre block of *x′*. Then *y* meets *x* neither in colour *i* nor in *g*, so it is centred in *E′*. This holds for all such *x* and *y*. So $t_\alpha \le 2(1 - d_\alpha)$.

An ordinary atom uses *E* and $j - 1$ labels in anchored colours. Summing over the 18 anchored colours, $D_0 \le 18 - \tfrac12\sum (j_x - 1)u_x$ over ordinary *x*. With (13),

$$O \ge 2 - \tfrac12\sum (3 - j_x)u_x - \delta, \qquad u(\mathcal R') + O \ge 17 - X - \delta .$$

Let $\psi_j'$ be the maximum of $-\tilde G_x$ over the index choices for ordinary atoms of index *j* with $k' - b' - e' \ge 1$, now without cutting off at 0. These numbers may be negative, but

$$-\psi_j' < 2.75 \qquad (1 \le j \le 19).$$

To see this, recall $\tau = .8$ and take $k' = j$, $l = b' = e' = 0$. Then $E = 0$, $b_x = j$, $C_x = -1.96 - .32j$ and $H_x = (j - 9.5)^{+}$. For *j* ≤ 12 we have $H_x < \tau\sqrt j$, so $\tilde G_x = -1.96 - .32j + 1.6\sqrt j \le .04$. For *j* ≥ 13 we have $H_x > \tau\sqrt j$, so $\tilde G_x = .68j - 11.46 + .64j/(j - 9.5)$. This is convex in *j*, negative at 13 and equal to 2.74 at 19. The representative saves at most $(1 - \tau)^2 = .04$ more. So the amount claimed for an ordinary atom is less than 3, as used in the proof of Lemma 8. The program also checks the displayed bound.

Take *p* with $\mu_p = \min(\beta(p), \nu(p)) > 0$ and *y* equal to 0 or to $\nu(p) - \mu_p$. Lemma 8 gives

$$B(2) + 17\mu_p + 2y < \sum u_x\bigl(\psi_{j_x}' + \mu_p + \tfrac12(3 - j_x)y\bigr) - \bigl((x_0 - \tau)^{+}\bigr)^2,$$

with $x_0$ the mass of the representative, or 0. The right side is at most $2W + M(\psi_1' + \mu_p + y - W)$, where *W* is the maximum of 0 and of $\psi_j' + \mu_p + \tfrac12(3-j)y$ for *j* ≥ 2. The program takes the best *p* and *y* and finds the opposite inequality.

## 8. Three or four free colours

The cases with three free colours, the directed edges and the claim that the outside atoms form one group follow QLY 24.3, and the directed edges also QLY 9.2. New are the use of Section 6 in the last case with three free colours and the last case with four.

From now on a colour is called multiple if it is active and a counted atom is centred there outside the main block. After deletion an active colour that is not multiple costs at most $p_1$.

**f = 3** (QLY 24.3, except for the payments). Here *r* = 17, $n_0 = 21$, *L* = 3.

*All three colours have ordinary atoms.* As in the proof of Lemma 6, $X + D_0 \le 3L + 3 = 12$. So (7) requires $B(3) + 9\gamma < 3\max(P, U)$.

*Two or three colours have none.* (6) requires $B(3) < \max(P, U)$.

*Exactly one colour, g, has none.* Let *i*, *i′* be the other two. If one of them is inactive, (6) requires $B(3) < \max(P, U) + U$. If one is active but not multiple, it requires $B(3) < P + p_1$. So let both be multiple. The label of a representative of *i* is used by the counted outside atoms of *i*. Hence it is in a free colour other than *i*, and it is not a main block. We write $i \to i'$ if a representative *x* of *i* has its label *E* in colour *i′*.

Suppose $i \to i'$. Let *y* be a representative of *i′*. It does not meet *x* in colour *i′*, because $E \ne M_{i'}$, and the only label of *x* is *E*. So *y* is in $M_i$, and it is a leaf there because its label is not a main block. Therefore the labels of the representatives of *i′* are in *g*. All of them are used by a counted outside atom of *i′*, which has one label in *g*. So *i′* has exactly one representative *y*, of mass *a*, with a label *E′* in *g*. A counted outside atom of *i* uses *E*, is centred outside $M_i$, and so meets *y* only at *E′*. The counted outside atoms of *i′* use *E′* as well. Thus the counted outside atoms of both colours have mass at most $2 - a$, and the total cost is at most

$$p_1 + v + (p_1 - v)a + v(2 - a) \le p_1 + 3v + (p_1 - 2v)^{+} .$$

So (6) requires that $B(3)$ be smaller than this. The case $i' \to i$ is the same.

Suppose that neither $i \to i'$ nor $i' \to i$. Then all labels of representatives are in *g*, and as before each of the two colours has one representative $x_i$, with a label $E_i$ in *g*. Each has at most 3 groups, so *X* ≤ 6. If $D_0 \le 11$, (7) requires $B(3) + 4\gamma < 2P$.

Let $D_0 > 11$. Both colours have two groups or more, so by Lemma 1 no bare double is centred in an anchored colour and in *i* or *i′*, and Section 6 applies. Take two ordinary atoms *x*, *x′* in different groups of *i*. A bare double centred in *i* and *i′* misses one of them in colour *i*, so it is centred in the block of *x* or of *x′* in colour *i′*. So these doubles have mass at most 2. In the same way the bare doubles centred in *g* and *i* are centred in at most 2 blocks of *g*, and those centred in *g* and *i′* in at most 2 blocks of *g*. In particular the bare doubles centred in *g* have mass more than 9, and *g* has at least 10 centre blocks.

We claim that all counted outside atoms of *i* are in one group. By the counts above the bare doubles that are centred in *g* and *i*, in *g* and *i′*, in *i* and *i′*, or in $E_i$ have mass at most 7. So there is a bare double *y* centred in *g*, not in $E_i$, and in an anchored colour *α*. Suppose $U_\alpha$ is in $M_i$. A counted outside atom *w* then meets $U_\alpha$ in $P_\alpha$, where *w* is a leaf. It uses $E_i$, so it does not meet *y* in *g*, nor in *α*. So *y* is in the centre block of *w*. This is the same block for all *w*. Suppose $U_\alpha$ is not in $M_i$. Then $x_i$ is a leaf in $P_\alpha$, and by the same argument *y* is in $M_i$. An outside atom *w* meets *y* neither in *i* nor in *g*, so it meets *y* in colour *α*, outside $P_\alpha$. Hence *w* meets $U_\alpha$ in the centre block of *w*, which contains $U_\alpha$. Again this is one block. The same holds for *i′*.

The representative and the counted outside atoms of *i* use a label in *g*, so they have costs $p_0$ and $v_0$. The two colours cost at most $2(v + v_0 + M(p_0 - v))$. Counted ordinary atoms have mass at most 4, bare doubles centred in *i* and *i′* at most 2. The blocks of *g* that are bad or contain the centre of a bare double with two free centre colours are at most 7. So $u(\mathcal R')$, *O* and the deleted ordinary mass add up to at least $21 - 4 - 2 - 7 - \delta = 8 - \delta$. Deleted atoms leave a gain of 5 per unit, more than $\mu$. So (14) requires $B(3) + 8\mu < 2(v + v_0 + M(p_0 - v))$.

**f = 4** (tests of QLY 24.1, 24.3 and 24.4; the last case is new). Here *r* = 16, $n_0 = 22$, *L* = 3.

*All four colours have ordinary atoms.* If all are active, use (9). Otherwise $X + D_0 \le 4L + 6 = 18$, and (7) requires $B(4) + 4\gamma < 3\max(P, U) + U$.

*Two or more colours have none.* (6) requires $B(4) < 2\max(P, U)$.

*Exactly one colour, g, has none.* If the other three are not all multiple, (6) requires $B(4) < 2\max(P, U) + \max(U, p_1)$.

Let the three colours be multiple, and use the undeleted costs, which are at most $3P$. Each of the three has two or three groups, so by Lemma 1 no bare double is centred in one of them and in an anchored colour. Section 6 applies. Let $g_i$ be the number of groups of *i* and $k_i$ the number of blocks of *g* in which a bare double with centre colours *g* and *i* is centred. Such a double misses all but at most one group in colour *i*, so its block of colour *g* contains the atoms of all groups but one. As in the case of three colours, $k_i \le 2$. If $g_i = 3$, any two such blocks of *g* contain a common ordinary atom, so $k_i \le 1$. In all cases $g_i + k_i \le 4$. External bare doubles in two of the three colours have mass at most 3. The ordinary atoms and the bare doubles centred in blocks of groups have mass at most $\sum g_i$. The blocks of *g* excluded from $\mathcal R'$ are at most $\sum k_i + 3$, and they carry mass at most 1 each. So $u(\mathcal R') + O \ge 22 - 12 - 3 - 3 - \delta = 4 - \delta$. (14) requires $B(4) + 4\mu < 3P$.

## 9. Five to sixteen free colours

For each *f* in this range one value of *τ* is fixed, and the following cases exhaust all possibilities. The tests are those of QLY 24.3 for case 1, 24.1 for case 2 and 24.4 for case 3, with the weights of Section 5.

1. Some free colour has no ordinary atom. Then (6) requires $B(f) < (f - 1)\max(P, U)$.
2. All free colours are active. Then (9) decides.
3. All free colours have ordinary atoms and $d < f$ of them are active. For each $d = 0, \dots, f - 1$ use (11), and if this fails use Lemma 6. The program tries $\lambda = a\gamma/8$ for $a = 0, \dots, 8$ in each of the three inequalities.

For *f* ≥ 12 test (11) is enough for every *d*. For $5 \le f \le 11$ Lemma 6 is needed only for the largest two or three values of *d*, as listed in Section 12. The rows 11, 14, 15 and 16 have $\tau < .684$ and use the wider range of refinement (ii).

## 10. Seventeen free colours

The cases *d* = 17 and *d* ≤ 15 use the tests of QLY 24.1 and 23.3. For *d* = 16 the argument is new, except that the step showing that an outside atom uses a second label $D_{i'}$ is that of QLY 9.2.

Here *r* = 3, $n_0 = 35$, $\kappa = 23/2$, and we take $\tau = .692$. Write $B = B(17)$. The bounds used are

$$p_1 \le .78127, \quad v \le .45445, \quad \psi_j \le .2955 \quad (3 \le j \le 17), \quad \psi_{18} \le .3687,$$

and $G_x \ge 0$ for *m* ≥ 2, $h > v$. The program recomputes these costs and checks the displayed bounds.

We also need lower bounds. The maxima $p_1$ and *v* are at least the value of $-G_x$ at any single index choice. Take *m* = 1 and $l = e' = 0$, so that $H_x = 0$. For $k' = b' = 2$ we get $E = 9/160$, $b_x = 311/160$ and $C_x = -1 - 2\tau$. For $k' = b' = 1$ we get $E = 19/640$, $b_x = 621/640$ and $C_x = -1 - 2\tau + z/2$. Hence

$$v \ge 1 + 2\tau - 2\tau\sqrt{311/160} > .4544, \qquad p_1 \ge 1 + 2\tau - \tfrac z2 - 2\tau\sqrt{621/640} > .7812 .$$

The program checks these two bounds as well. In particular $p_1 - v > .7812 - .45445 > .3267$.

If *d* = 17, (9) decides. If *d* ≤ 15, (6) requires $B < 35v + 15(p_1 - v)$. Both fail. Let *d* = 16, and let *g* be the free colour that is not active.

**Losses.** Use deletion. Let $a_i$ be the mass of the representatives of the active colour *i* and $S = \sum (1 - a_i)$ over the 16 active colours. For every nonanchor that is neither a representative nor a user let its loss be *v* minus its cost, where deleted atoms and atoms with *m* ≥ 2 have cost at most 0. Rewriting (6),

$$(p_1 - v)S + \sum_x \mathrm{loss}(x)u_x + (\kappa - v)(\delta + \xi) < \Lambda, \qquad \Lambda = 19v + 16p_1 - B < .117. \qquad (15)$$

Call such an atom good if it is ordinary, uses no label of a main block and has *j* equal to 2, 18 or 19. All others are bad; their loss is at least $v - .2955 \ge .4544 - .2955 = .1589$. Let *b* be the bad mass and *c* the mass of the good atoms with *j* = 18, whose loss is at least $v - .3687 \ge .4544 - .3687 = .0857$.

**Good atoms in one free colour.** By (1) the centre block of an ordinary atom with *j* = 2 has mass more than 17, and a main block more than 18. A good atom with *j* ≥ 18 has at least two labels in anchored colours. It is not a user, so these anchors are leaves of its centre block. As there are only three anchors, at most one block of each free colour is the centre block of good atoms with *j* ≥ 18, and this block contains leaves of mass at least $2 - \delta$.

Let $Y_i$ be the mass of the good atoms centred in the active colour *i* outside $M_i$. We claim $Y_i \le 1 + (1 - a_i)$. If *i* has one representative, all these atoms use its label, so $Y_i \le 2 - a_i$. Let *i* have two representatives or more. If some of the atoms has *j* = 2, Lemma 3 leaves only one block outside $M_i$, and $Y_i \le 1$. If all have *j* ≥ 18, they are again centred in one block. We also note that all good atoms with *j* = 2 centred in *i* outside $M_i$ are in one block, because $18 + 17 + 17 > 39$.

Let $X_g$ be the mass of the good atoms centred in *g*. Atoms centred in the 16 main blocks have mass at most 16. So

$$35 + \delta + \xi \le 2\delta + 16 + \sum Y_i + X_g + b. \qquad (16)$$

With $\sum Y_i \le 16 + S$ this gives $X_g \ge 3 - \delta - S - b$. By (15), $\delta + S + b < \Lambda/.1589 < 1$. So $X_g > 2$.

**Few Qs in colour g.** In *g* at most two blocks are centre blocks of good atoms with *j* = 2, and at most one is a centre block of good atoms with *j* ≥ 18. Since $X_g > 2$, all three exist and are different. Call them $C_1, C_2$, of mass more than 17 each, and $C_3$, and let $s_1, s_2, s_3$ be the masses of their centres. So $X_g \le s_1 + s_2 + s_3$. The block $C_3$ contains leaves of mass at least $2 - \delta$. Outside $C_1$ and $C_2$ there is mass less than $4 + \xi$, and the Qs there have mass at most $4 + \xi - (2 - \delta) - s_3$. In $C_1$ and $C_2$ the Qs have mass at most $2(1 - s_1)$ and $2(1 - s_2)$. Altogether the mass $T_g$ of the Qs in colour *g* satisfies

$$T_g \le 6 + \delta + \xi - 2(s_1 + s_2 + s_3) + s_3 \le 7 + \delta + \xi - 2X_g. \qquad (17)$$

**Good outside atoms without a label in g.** Consider the good atoms counted in $\sum Y_i$ that use no label in *g*. None has *j* = 19, since such an atom has a Q role in every colour but its own. Those with *j* = 18 have mass at most *c*. Let $y_i$ be the mass of those with *j* = 2 centred in *i*, and $y = \sum y_i$. Then $y_i \le 1$.

For each active colour fix a representative $R_i$ with label $D_i$. Claim: if *w* is an atom counted in $y_i$, then *i* has exactly one representative, its label $D_i$ is in an active colour *i′*, and *w* uses $D_i$ and $D_{i'}$, which are different.

By (D) the atom *w* uses the labels of all representatives of *i*, and these are in free colours other than *i*. They are not in *g*, and they are not main blocks. Let *R* be a representative of *i* with label *D* in the active colour *i′*. As $D \ne M_{i'}$, the atoms *R* and $R_{i'}$ can meet only in $M_i$. So *w* does not meet $R_{i'}$ in colour *i*; it does not meet it in colour *i′* either, where *w* is at *D* and $R_{i'}$ is centred in $M_{i'}$. So *w* uses $D_{i'}$, which is not in colour *i′* and hence differs from *D*. It remains to exclude two representatives of *i*. Let their labels be *D′* in colour *i′* and *D′′* in colour *i′′*. These are the two labels of *w*, so $i' \ne i''$. By what was just shown, $D_{i'}$ is a label of *w* and not in colour *i′*, so $D_{i'} = D''$. In the same way $D_{i''} = D'$. Neither is a main block. In colour *i′* the atom $R_{i'}$ is in $M_{i'}$ and $R_{i''}$ is at *D′*, so they do not meet there. The same holds in colour *i′′*. In every other colour both are leaves. This is a contradiction, and three representatives are impossible since *w* has two labels.

The at most 16 blocks $D_i$ have capacity 2 each. The atoms counted in *y* use two of them. For each *i* with $y_i > 0$ the single representative $R_i$, of mass $a_i \ge y_i - (1 - a_i)$, uses one. So $2y + (y - S) \le 32$, that is

$$y \le (32 + S)/3. \qquad (18)$$

**End.** We have $\sum Y_i \le T_g + c + y$. Insert (17) and (18), and the lower bound for $\sum Y_i$ from (16):

$$19 - \delta + \xi - X_g - b \le 7 + \delta + \xi - 2X_g + c + (32 + S)/3 .$$

So $4/3 + X_g \le 2\delta + b + c + S/3$. With $X_g \ge 3 - \delta - S - b$,

$$13/3 \le 3\delta + 2b + c + \tfrac43 S .$$

By (15) the right side is at most $\Lambda$ times the largest of $3/(\kappa - v)$, $2/.1589$, $1/.0857$ and $4/(3p_1 - 3v)$. This is less than 1.5, a contradiction.

## 11. Eighteen, nineteen or twenty free colours

This section follows QLY 23.1 for 18 free colours, and Lemma 21.2 with Section 11 for 19 and 20. We use other constants, and for 19 free colours we treat one more kind of atom.

Now *r* ≤ 2 and we use (G). In all three cases $\tau = .69$ in this step. Let $p_1$ and *v* be the largest values of $-G_x$ for ordinary atoms with *j* = 1 and with *j* ≥ 2. Let $a_0$ be the largest value of $-G_x$ over the choices *m* = 0, $k' + l \ge 19$, that is, 19 for one leaf role and 20 for none. This covers all atoms without centre that are not users. (For *f* = 19 only $k' + l = 19$ occurs, since an atom with only Q roles is a user there. We use the same $a_0$ in both cases; it is at least as large as needed.) The program checks $G_x \ge 0$ for *m* ≥ 2, $G_x \ge -2$ for all choices, with *m* = 1, $k' = l = 0$ included, where $G_x = -2 + (1 - \tau)^2$ as in Section 4, $p_1 > v$ and $a_0 > v$. As *r* ≤ 2 we have *δ* < 2, so

$$(38 - a)\delta - 2\sum \delta_\alpha^2 - \delta^2 + (18 - z/2)a \ge (38 - a - 2 - 2)\delta + a\delta = 34\delta .$$

Users cost at most $4\delta$. Let *A* be the mass of all representatives, so $A \le f$, and *T* the mass of the atoms without centre that are not users. The ordinary atoms and these atoms have mass at most $18 + f + \delta + \xi$. So (G) gives

$$B(f) < v(18 + f) + (p_1 - v)A + (a_0 - v)T, \qquad (19)$$

because the terms in *δ* and *ξ* on the left are larger than those on the right.

**f = 18** (QLY 23.1). By (D) *T* = 0. So (19) requires $B(18) < 18(p_1 + v)$, which fails.

**A bound for A when f is 19 or 20** (QLY 11.1). Let $T > c$ with $c = .344 > 6 - 4\sqrt2$. Then

$$(T - c)A \le T^2 + 2T. \qquad (20)$$

This is Lemma 11.1 of QLY in a special case. *Proof.* Let $\mathcal T$ be the set of the atoms counted in *T* and *F* the mass of those without leaf role. For a label *B* let $x_B$ and $y_B$ be the masses of members of $\mathcal T$ and of representatives that use it. A member *x* of $\mathcal T$ meets a representative *y* in one of three ways. First, *x* is a leaf in the centre block of *y*. The total of the products $u_x u_y$ for this is at most $T - F$, because *x* has only one leaf role and centres of one block have mass at most 1. Second, *x* is a Q in the centre block *B* of *y*. For fixed *x* and *B* the representatives centred there have mass at most $s_B \le 2 - s_B - t_B$, which is a term of $\eta_x$. Third, both use a common label. Hence

$$TA \le (T - F) + \sum_{x \in \mathcal T} u_x\eta_x + \sum_B x_B y_B .$$

By (2), $\sum u_x(\rho_x + \eta_x) = (1 - \xi)T + F - \sum j_x u_x^2$ over $\mathcal T$. Counting common labels, $\sum u_x\rho_x + \sum j_x u_x^2 \ge \sum_B x_B^2 - T^2$. So $\sum u_x\eta_x \le (1 - \xi)T + F - \sum x_B^2 + T^2$ and

$$TA \le T^2 + 2T + \sum_B (x_B y_B - x_B^2).$$

For $x, y \ge 0$ with $x + y \le 2$ we have $xy - x^2 \le (6 - 4\sqrt2)y$. Both sides are affine in *y*. At *y* = 0 this is clear. At $y = 2 - x > 0$ the quotient of the left side by *y* is $6 - 2y - 4/y \le 6 - 4\sqrt2$. Finally $\sum y_B \le A$, since a representative has one label. ∎

**T is larger than 3 when f is 19 or 20** (QLY 21.2). Let $A_0(T)$ be the number for which (19) with $A = A_0(T)$ is an equality. It is affine and decreasing in *T*, and $A > A_0(T)$. Let $A_0(T_1) = f$. As $A \le f$, we have $T > T_1$, and the program checks $c < T_1 < 3$. If *T* ≤ 3, then by (20) the function

$$(T - c)A_0(T) - T^2 - 2T$$

is not positive at *T*. But it is concave, and the program finds it positive at $T_1$ and at 3. So *T* > 3.

**f = 19** (QLY 11.2 and 21.2, except for the case *m* = 1, *j* = 19). Let *U* be the anchor. No member of $\mathcal T$ is a user, so each has its only leaf role in $P_\alpha$, where *α* is the anchored colour. Use (3) with $b = 1/4$. The left side is positive. We bound the terms on the right, which we call scores; the terms $-u_x e_x$ are dropped.

- The anchor has *j* = 0, *m* = 1, and score $\tfrac32 u - \tfrac12 \le 1$.
- An atom without centre and with one leaf role has *j* = 18, $u_x \le 1/18$. Its score per unit mass, $L_{0,18} - 18u - 1/(2u)$, increases up to $u = 1/18$ and is at most $1 - 17/4 = -13/4$. So $\mathcal T$ has total score at most $-13T/4$. An atom with only Q roles is a user and has score at most $1/4$ per unit in the same way.
- Let *m* ≥ 1, *j* ≥ 1. The score is at most 0 if $L_{mj} \le 0$ or $L_{mj}^2 \le 2j$. The program checks that among all $1 \le m \le j + 1 \le 20$ this fails only for $(m, j) = (1, 1)$ and $(1, 19)$.
- A representative of mass *x*. A member of $\mathcal T$ meets it as a Q in its centre block, where Qs have mass at most $2 - 2x$, or at its label, where they have mass at most $2 - x$. So $3 < T \le 4 - 3x$ and $x < 1/3$. The score per unit $\tfrac74 - x - 1/(2x)$ increases for $x^2 < 1/2$ and is negative at $1/3$.
- An atom *x* with $(m, j) = (1, 19)$ that is not a user. This atom is not covered by the test in QLY, which stops at 18. Its score per unit is at most $\tfrac{25}{4} - 2\sqrt{19/2} < .0856$. It has a positive role in every colour. By (D) its centre is in a free colour, and in the anchored colour it is a Q outside the anchor block. So *U* meets *x* as a leaf in the centre block of *x*. In each of the 19 free colours only one block contains *U*, so these atoms have mass at most 19 and total score at most $19(\tfrac{25}{4} - 2\sqrt{19/2}) = 1.6261\dots$.
- Users have score at most 1 per unit, by the items above and since $\tfrac74 - x - 1/(2x) \le \tfrac74 - \sqrt2$, and mass at most $2\delta$. For the anchor block $d_Bh_B \ge 17\delta$, which is more.

Therefore $0 < 1 - \tfrac{13}{4}\cdot 3 + 1.6262 = -7.1238$, a contradiction.

**f = 20** (QLY 11.3 and 21.2). There is no anchor and no user. First, some atom has *j* ≤ 4. Otherwise multiply all masses by $38/N$ and apply (E). Self-contacts are kept, so *j* ≥ 5 still holds for all atoms. Consider the terms on the right of (4).

- *m* = 0: by (2) with *ξ* = 0, either *j* = 19 and the term is $-(19u - 2)^2/19 \le 0$, or *j* = 18, $u \le 1/18$ and the term is negative.
- *m* ≥ 2: the term is at most $1/j - 4/19 < 0$, since $4j \ge 20$.
- *m* = 1: the term is at most $(3 - 4\sqrt{j/19})u$. The centre block *B* has $h_B > 17 - j$ by (1), so $\lceil h_B/2 \rceil - 1 \ge c_j = \max(0, \lfloor (17 - j)/2 \rfloor)$. The program checks $3 - 4\sqrt{j/19} < 4c_j/19$ for $5 \le j \le 19$.

The centres of a block have mass at most 1. If some term were positive, the right side of (4) would be less than $\tfrac4{19}\sum (\lceil h_B/2 \rceil - 1) \le \tfrac4{19}(361 - p)$, contrary to (4). So no term is positive, and (4) with *p* ≤ 361 gives *p* = 361. By (E) this is impossible for a strict model.

Fix an atom with *j* ≤ 4. By (2) it has a centre. It has at most 5 centre or Q roles, and an atom with only Q roles must meet it at one of them as a Q. Each block has Q mass at most 2. So the mass *F* of the atoms with only Q roles is at most 10.

Now use (F) with new values $\tau = .605$ and $b = .211$. (The values $.7$ and $.25$ of QLY fail for 20 colours.) They satisfy the condition in (F), and $b \ge 2/19$. The step above that gave *T* > 3 is a separate inequality with its own *τ*, and *T*, *F* and *A* do not depend on *τ*. Per unit mass an atom with *m* ≥ 1, *j* ≥ 1 contributes to the right side at most $\Psi_m(j + 1 - m) + \tfrac12L_{mj} - \sqrt{2bj}$. Let $P_0$ be this number at $(1, 1)$ and $V_0$ the maximum over all other pairs with $1 \le m \le j + 1 \le 20$, including $(1, 19)$. As for 19 colours above, an atom with *m* = 0 contributes at most

$$W_0 = \Psi_0(19) + \tfrac12(1 - 17b) \quad \text{or} \quad F_0 = \Psi_0(20) + \tfrac12b,$$

with one leaf role or with none; this uses $b \ge 2/19$. The program finds $P_0 = .9838\dots$, $V_0 = .5021\dots$, $W_0 = -.4719\dots$, $F_0 = .9694\dots$, $B(20) = 25.1165\dots$. Let *d* be the number of active colours and $\Sigma = \sum d_B h_B$ over centre blocks. Since $C \ge p$ and $V_0 < 38$,

$$B(20) < V_0(38 - T) + (P_0 - V_0)d + W_0(T - F) + F_0F - \tfrac12\Sigma. \qquad (21)$$

*No active colour.* As $W_0 < V_0 < F_0$, the right side is at most $38V_0 + 10(F_0 - V_0)$. The program finds $B(20)$ larger.

*Some active colour.* Take a representative of an active colour *i*. At most mass 2 of $\mathcal T$ uses its label, so mass at least $T - 2$ of $\mathcal T$ is in $M_i$, as Q or as leaf. An atom of $\mathcal T$ has at most one leaf role, so the leaves in all main blocks together have mass at most $T - F$. The Qs in $M_i$ have mass at most $2d_B$, and $h_B \ge 16$ by (1). So $\Sigma \ge 8(d(T - 2) - (T - F))^{+}$. Put $c' = \min(F_0 - W_0, 4)$. Then

$$W_0(T - F) + F_0F - \tfrac12\Sigma \le F_0T - (F_0 - W_0)(T - F) - c'\bigl(d(T - 2) - (T - F)\bigr) \le F_0T - c'd(T - 2),$$

and (21) requires

$$B(20) < V_0(38 - T) + (P_0 - V_0)d + F_0T - c'd(T - 2).$$

Here $3 < T \le 38$, since a representative has mass at least *ξ*: otherwise removing it would leave a strict model with fewer atoms. Also $1 \le d \le 20$. For fixed *d* the right side is affine in *T*, and for fixed *T* it is affine in *d*. So its maximum is taken with *T* equal to 3 or 38 and *d* equal to 1 or 20. The program finds each of these four values smaller than $B(20)$.

## 12. Table and program

The program [cycles_twenty_colours.py](code/cycles_twenty_colours.py) uses only the Python standard library and exact fractions. Square roots are replaced by rational bounds on the unfavourable side. It lists all index choices for the costs, all lists allowed by Lemma 4, and all tests named above. It prints each row with its margin and each test with its margin, rounded down to four decimals. It ends with an error status if a row is missing, a side condition fails or a margin is not positive. It runs in about ten seconds. From the top folder of the repository the command is

```
python3 erdos-555/code/cycles_twenty_colours.py
```

The margin of a test is the left side minus the right side of the inequality that has to hold for a contradiction; units differ from test to test. The last line it prints is: all 21 rows closed, smallest margin 0.0360.

In the names of the tests, a colour is empty if it has no ordinary atom and represented otherwise; multiple and edge are as in Section 8; total means (11) and joint means Lemma 6; count means a bound by masses alone; centreless mass is *T*, and D0 is $D_0$.

Column f is the number of free colours. All rows use (A) to (D); rows 0 to 17 also use (I), and rows 3 to 17 use (8) and deletion.

| f | r | 1000 tau | margin | tightest test | used |
|---|---|---|---|---|---|
| 0 | 20 | 812 | 16.0231 | all atoms have three centres | (H); (6) |
| 1 | 19 | 848 | 0.2690 | no ordinary atom | (H); Lemma 1; (6), (7) |
| 2 | 18 | 800 | 0.1010 | common centre block, D0 above 9 | (H), (H1) to (H3); Lemmas 1, 7, 8; (6), (7), (14) |
| 3 | 17 | 800 | 0.0360 | one empty, a directed edge | (H), (H1) to (H3); Lemmas 1 to 4, 7, 8; (6), (7), (14) |
| 4 | 16 | 784 | 0.1211 | one empty, three multiple | (H), (H1), (H2); Lemmas 1 to 5, 7, 8; (6), (7), (9), (14) |
| 5 | 15 | 768 | 0.0779 | an empty colour | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 6 | 14 | 758 | 0.1638 | d=4, joint | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 7 | 13 | 728 | 0.0762 | d=6, joint | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 8 | 12 | 732 | 0.1590 | d=7, joint | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 9 | 11 | 712 | 0.1508 | d=8, joint | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 10 | 10 | 696 | 0.1703 | d=9, joint | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 11 | 9 | 680 | 0.1622 | d=10, joint | (H), (H1); Lemmas 1 to 6; (6), (7), (9), (11) |
| 12 | 8 | 696 | 0.2673 | d=11, total | (H), (H1); Lemmas 1 to 5; (6), (9), (11) |
| 13 | 7 | 686 | 0.3548 | d=12, total | (H), (H1); Lemmas 1 to 5; (6), (9), (11) |
| 14 | 6 | 680 | 0.5037 | d=13, total | (H), (H1); Lemmas 1 to 5; (6), (9), (11) |
| 15 | 5 | 670 | 0.4151 | d=14, total | (H), (H1); Lemmas 1 to 5; (6), (9), (11) |
| 16 | 4 | 666 | 0.1342 | all active | (H), (H1); Lemmas 1 to 5; (6), (9), (11) |
| 17 | 3 | 692 | 0.2099 | d at most 15, count | (H); Lemmas 3, 5; (6), (9), Section 10 |
| 18 | 2 | 690 | 0.1156 | mass count | (G); (19) |
| 19 | 1 | 690 | 0.0833 | score of a representative | (G), (C); (19), (20), Section 11 |
| 20 | 0 | 690, 605 | 0.3004 | an atom with at most five positive roles | (G), (F), (E); (19) to (21), Section 11 |

For five to sixteen free colours the cases are as follows. The columns give the margin of (9), the margin when a colour has no ordinary atom, the values of d settled by (11) with the smallest margin, and the values of d settled by Lemma 6 with the smallest margin.

| f | all active | an empty colour | d by (11) | least margin | d by Lemma 6 | least margin |
|---|---|---|---|---|---|---|
| 5 | 0.3679 | 0.0779 | 0 to 1 | 0.1652 | 2 to 4 | 0.0951 |
| 6 | 0.5044 | 0.1994 | 0 to 2 | 0.2934 | 3 to 5 | 0.1638 |
| 7 | 0.3948 | 0.2490 | 0 to 3 | 0.2012 | 4 to 6 | 0.0762 |
| 8 | 0.6582 | 0.5728 | 0 to 5 | 0.2664 | 6 to 7 | 0.1590 |
| 9 | 0.6011 | 0.5945 | 0 to 6 | 0.2400 | 7 to 8 | 0.1508 |
| 10 | 0.5587 | 0.6379 | 0 to 7 | 0.2445 | 8 to 9 | 0.1703 |
| 11 | 0.4784 | 0.6522 | 0 to 8 | 0.2195 | 9 to 10 | 0.1622 |
| 12 | 0.9452 | 1.1699 | 0 to 11 | 0.2673 | none |  |
| 13 | 0.9558 | 1.2731 | 0 to 12 | 0.3548 | none |  |
| 14 | 1.0249 | 1.4315 | 0 to 13 | 0.5037 | none |  |
| 15 | 0.5263 | 1.5073 | 0 to 14 | 0.4151 | none |  |
| 16 | 0.1342 | 1.4987 | 0 to 15 | 0.3068 | none |  |

The other rows, test by test:

| f | test | margin |
|---|---|---|
| 0 | all atoms have three centres | 16.0231 |
| 1 | ordinary atoms present | 1.1731 |
| 1 | no ordinary atom | 0.2690 |
| 2 | no ordinary atom | 0.5600 |
| 2 | both colours represented | 3.2135 |
| 2 | one colour, one group | 0.1560 |
| 2 | common centre block, D0 at most 9 | 2.1867 |
| 2 | common centre block, D0 above 9 | 0.1010 |
| 2 | common pure block, residual | 0.1094 |
| 2 | common pure block, selected | 0.1121 |
| 3 | all colours represented | 1.0710 |
| 3 | two empty colours | 0.7960 |
| 3 | one empty, one inactive | 0.0467 |
| 3 | one empty, one without outside atoms | 0.0921 |
| 3 | one empty, a directed edge | 0.0360 |
| 3 | one empty, no edge, D0 at most 11 | 0.7978 |
| 3 | one empty, no edge, D0 above 11 | 0.1004 |
| 4 | all colours active | 0.2651 |
| 4 | all represented, one or more inactive | 0.2969 |
| 4 | two or more empty colours | 1.0220 |
| 4 | one empty, the others not all multiple | 0.2582 |
| 4 | one empty, three multiple | 0.1211 |
| 17 | d at most 15, count | 0.2099 |
| 17 | d = 16, three blocks | 0.2653 |
| 17 | d = 16, final count | 2.8640 |
| 17 | d = 17, all active | 0.4652 |
| 18 | mass count | 0.1156 |
| 19 | centreless mass above 3 | 9.6696 |
| 19 | score of a representative | 0.0833 |
| 19 | final sum | 7.1238 |
| 20 | centreless mass above 3 | 23.3293 |
| 20 | an atom with at most five positive roles | 0.3004 |
| 20 | no representative | 1.3632 |
| 20 | some representative | 5.5941 |

## 13. Conclusion

The rows $f = 0, \dots, 20$ cover every number of anchors. In each row a strict model for 20 colours leads to a contradiction. So the largest mass of a model with 20 colours is at most 38. By (A) it is at least 38, and the leading coefficient is 19 for even cycles and for paths. This proves the theorem, given the quoted results of Section 2.

The proof does not extend to 21 colours as it stands (for 21 and 22 colours see [proof-cycles-twenty-one-colours.md](proof-cycles-twenty-one-colours.md)), and it gives no information about the error terms.
