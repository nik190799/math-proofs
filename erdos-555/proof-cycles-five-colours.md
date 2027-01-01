# Long even cycles in five colours: R₅(C₂ₙ) < 8.3354n for large n

*Stronger results claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026, before this page, state the factor 2(k-1) for 5 ≤ k ≤ 19, a factor below 2(k-1)+1/4 for every k ≥ 20, and the exact five-colour values for long cycles. This covers every bound for five or more colours on this page. We learned of it on 31 December 2026 and have not checked its proof. The proof here is independent of theirs.

*A smaller factor, 8.1, is on the page [proof-cycles-five-colours-2.md](proof-cycles-five-colours-2.md). Its proof uses a larger computer check. We keep the proof below because it is mostly by hand.*

## 1. Result

R_k(C_{2n}) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a cycle C_{2n} with 2n edges, all of one colour. P_m is the path with m points.

**Theorem 1.** Let B = (68+√6730)/18 = 8.33536... Then R_5(C_{2n}) ≤ (B+o(1))·n as n → ∞. So R_5(C_{2n}) < 8.3354·n for all large n. Also R_5(P_m) ≤ (B/2)·m+o(m) as m → ∞.

The proof is by hand, except for one input: the four-colour value 6 of the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md), whose proof uses a computer. It is used once, in part (c) of Section 5.2. Without it the proof below gives 8.345 instead of 8.3354 (Section 5.4).

**What was known.**

- *Lower bound.* R_5(C_{2n}) ≥ 8(n-1)+2 (Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, New lower bounds on the multicolor Ramsey numbers R_r(C_{2m}), Graphs Combin. 22, 2006; for k colours their bound is 2(k-1)(n-1)+2).
- *Upper bound.* R_5(C_{2n}) ≤ 9n+o(n) (C. Knierim and P. Su, Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128; for k colours their factor is 2k-1). The page [proof-cycles-even-colours.md](proof-cycles-even-colours.md) has a factor that is smaller by 2/16809. The page [proof-cycles-five-or-more-colours.md](proof-cycles-five-or-more-colours.md) treats every k ≥ 5 by a shorter proof that does not use the four-colour value. For k = 5 it gives the factor 4+√21 < 8.583, which is weaker than Theorem 1. Apart from these two pages we have not found a factor below 9 for five colours, but we may have missed one.
- *Expected value.* It is conjectured that R_k(P_m) = (k-1)m+o(m) for every k ≥ 3 (stated in arXiv 2611.15376, Section 5). (Added on 1 January 2027: this is false for every sufficiently large number of colours, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md).) For even cycles the same constructions suggest R_5(C_{2n}) = 8n+o(n).
- *Four colours.* R_4(C_{2n}) = 6n+o(n), see [proof-cycles-four-colours.md](proof-cycles-four-colours.md). That page also names an earlier text of C. Qiao, Z. Lu and Q. Ying that states the same value.

**What is not claimed.** We do not prove the factor 8. By the lower bound and Theorem 1, R_5(C_{2n})/n lies between 8-o(1) and B+o(1). We do not know whether it tends to 8. Theorem 1 is about n → ∞ and gives no explicit n, because the reduction uses the regularity lemma.

This text has not been peer reviewed. It is not formalised in Lean.

Worked out with the help of an AI assistant. No human expert has read this proof yet.

## 2. From cycles to weighted types

**Covers and systems.** A *fractional cover* of a graph gives every point a number ≥ 0 such that the two numbers at every edge add up to at least 1. Let ν∗ be the least possible sum. It is well known that a cover with sum ν∗ can be chosen with values in {0, 1/2, 1}. Let ν ≥ 1 be real. A *5-system of capacity ν* is a finite set V in which every pair of different points has exactly one of five colours, such that ν∗(C) ≤ ν for every component C of the graph of the pairs of one colour.

**Types.** There are s colours; here s = 5, and s = 4 occurs once. A *type* x gives every colour c a *label* and a *value* x_c in {0, 1/2, 1}. If the value is 1, 1/2 or 0, we say that x has a *hub*, a *half* or a *zero* in c, at this label. Two types x and y are *compatible through c* if they have the same label in c and x_c+y_c ≥ 1. We also say that they *meet* in c, or at this label. A finite set P of different types is *legal* if any two different types of P are compatible through some colour, and every type of P has a value ≥ 1/2 (so it meets itself). Labels of different colours have nothing to do with each other.

Give every type of a legal set P a weight w_x ≥ 0. The *load* of a label of colour c is the sum of w_x·x_c over the types x with this label in c. We require that all loads are at most 1. The *value* of (P, w) is T = Σ w_x. Let M(s) be the supremum of T over all legal sets and all such weights.

**Theorem 2.** M(5) ≤ B = (68+√6730)/18.

*Theorem 2 implies Theorem 1.* There are three steps.

*Step 1: every 5-system V of capacity ν has at most M(5)·ν+1 points.* In every colour take a cover with values in {0, 1/2, 1} and sum ν∗ ≤ ν for every component. The type of a point has in colour c the component of the point as label and its number in the cover as value. Two different points of V have a pair of some colour c. So they lie in one component of colour c, and their two numbers there add up to at least 1. So

- two different points with different types have compatible types;
- there is at most one point whose type has only the value 0, because two such points would have numbers with the sum 0 in the colour of their pair.

Remove this point, if there is one. The types of the other points form a legal set. Give every type the weight (number of the points of this type)/ν. The load of a label is the sum of a cover of one component, or a part of this sum, divided by ν. So it is at most 1. The number of points left is ν·T ≤ ν·M(5).

*Step 2: from systems to cycles.* Lemma 1 of the page [proof-cycles-several-even.md](proof-cycles-several-even.md), for s = 5 colours and without odd colours (r = 0), says: let β ≥ 1, and suppose that for every ε' > 0 there is a ν_0 such that every 5-system of capacity ν ≥ ν_0 has at most (β+ε')ν points. Then for every ε > 0 we have R_5(C_{2n}) ≤ (β+ε)n for all large n. We use it with β = B. By Step 1 and Theorem 2, a 5-system of capacity ν ≥ 1/ε' has at most Bν+1 ≤ (B+ε')ν points. So the condition holds. The proof of that lemma uses the regularity lemma and connected matchings, a method of Łuczak.

*Step 3: paths.* Let n = ⌈m/2⌉. Then P_m lies in C_{2n}, for m ≥ 3. So R_5(P_m) ≤ R_5(C_{2n}) ≤ (B+o(1))·(m+1)/2. ∎

The rest of this page proves Theorem 2.

## 3. Two counts

**3.0 Setting.** Fix a legal set P for five colours. All types have five labels, one in every colour. For given P the possible weights form a bounded polytope, because a type with a value ≥ 1/2 has a weight ≤ 2. So the maximum of T is attained at a vertex w. Delete the types of weight 0. The set stays legal. So we may assume that all types of P have positive weight. Call a label *full* if its load is 1. As w is a vertex, the conditions that hold with equality determine w. They all belong to full labels, because no weight is 0. So

(V) #P ≤ number of full labels.

If T ≤ 8, there is nothing to prove. So we assume T > 8 and write **T = 8+d** with d > 0.

*Notation.* For a type x let b be the number of its hubs, a the number of its halves and p = a+b ≥ 1. We call x a *(b,a)-type*. A (1,0)-type is called *pure*. For a label K let H_K, Q_K and I_K be the total weights of the types that have a hub, a half and a zero at K, and G_K = H_K+Q_K+I_K. We leave out the index when it is clear. As the load is H+Q/2 ≤ 1,

(1) Q ≤ 2-2H, H ≤ 1 and H+Q ≤ 2-H, with Q = 2-2H at a full label.

For types x and y let m(x,y) be the number of colours in which they meet, and h(x,y) the number of labels at which both have a hub. So m(x,y) ≥ h(x,y), m(x,y) ≥ 1, and m(x,x) = p. A *one-hub type* is a type with b = 1.

**3.1 Counting pairs.** Consider the ordered pairs (x,y), where x = y is allowed, that meet at the label K. Their weights w_x·w_y add up to H²+2HQ+2HI+Q² = 2G_K-D_K, where

(2) D_K = 2G(1-H)+H²-Q² = H(2-H)+Q(2-2H-Q)+2I(1-H) ≥ H(2-H) ≥ H.

Add this up over all labels. Σ_K G_K = 5T. The pair (x,x) is counted p times, and (x,y) is counted m(x,y) times. All pairs together have the weight T². So

(3) T(10-T) = Σ_K D_K + Σ_x (p-1)w_x² + Σ_{x≠y} (m(x,y)-1)w_x w_y.

Sums over x ≠ y are over ordered pairs.

**3.2 First count.** Let 0 < μ < 1. For a label K let R_K = (1-μ)H-(μ/2)Q, plus μ if K is full. At a full label Q = 2-2H, and so R_K = H. At other labels R_K ≤ H. Put E_K = D_K-R_K. As Q ≤ 2-2H, we have D_K-H ≥ 2G(1-H)+H²-4(1-H)²-H = (1-H)(2G-4+3H). By (2) also D_K-H ≥ H(1-H). So

(4) E_K ≥ (1-H)(2G-4+3H) and E_K ≥ H(1-H) ≥ 0.

By (V), Σ_K R_K ≥ Σ_x [((1-μ)b-(μ/2)a)w_x+μ]. So (3) gives

(5) T(10-T) ≥ Σ_x c(x) + Σ_K E_K + Σ_{x≠y} (m(x,y)-1)w_x w_y, where c(x) = ((1-μ)b-(μ/2)a)w+μ+(p-1)w² and w = w_x.

We mostly use μ = 4/9. Then μ+(p-1)w² ≥ 2√(μ(p-1))·w gives c(x) ≥ rate(b,a)·w for p ≥ 2, where rate(b,a) = (5b-2a)/9+(4/3)√(p-1). For the types with few hubs:

- pure: c = (5/9)w+4/9;
- (1,1): c = w/3+4/9+w² = (5/3)w+(w-2/3)².

Put γ = (4/3)√2-14/9 = 0.33006... and κ = 7/3-(4/3)√2 = 0.44771... For fixed b the function rate(b,a) is concave in a. So it is enough to look at the smallest and the largest a, and

(6) rate(1,a) ≥ rate(1,2) = 5/3+γ = 22/9-κ for a = 2, 3, 4; rate(b,a) ≥ 22/9 and rate(b,a) ≥ 5/3+γb for b ≥ 2.

**3.3 Second count, if every type has a hub.** We have Σ_K H_K = Σ_x b·w_x and Σ_K H_K² = Σ_x b·w_x²+Σ_{x≠y} h(x,y)w_x w_y. By (2), D_K ≥ 2H-H² at every label, and D_K ≥ 1-(1-H)² at every full label. So Σ_K D_K is at least Σ_K (2H-H²), and also at least (number of full labels)-Σ_{K full} (1-H)². We take the mean of these two bounds in (3), use (V), and subtract 2T:

T(8-T) ≥ Σ_x [1/2+(b-2)w+(a-1+b/2)w²] + Σ_{x≠y} (m-1-h/2)w_x w_y - Σ_{K full} (1-H_K)²/2.

(The coefficient of w² is p-1-b/2 = a-1+b/2.) At a full label 1-H = Q/2 and Q ≤ 2, so (1-H)²/2 = Q²/8 ≤ Q/4. And Σ_K Q_K = Σ_x a·w_x. So

(7) T(8-T) ≥ Σ_x S(x) + Σ_{x≠y} (m-1-h/2)w_x w_y, where S(x) = 1/2+(b-2)w-(a/4)w+(a-1+b/2)w².

If m > h, then m-1-h/2 ≥ h/2 ≥ 0. If m = h ≥ 2, then m-1-h/2 = h/2-1 ≥ 0. So only pairs with m = h = 1 can give a negative term, and an unordered pair of this kind costs w_x w_y. We call these pairs *hub-only*: the two types meet at one label only, and both have a hub there.

A type x with b ≥ 2 pays for all hub-only pairs that contain it. Indeed, at each of its b hub labels the other hubs have a weight ≤ 1-w. So these pairs cost at most b·w(1-w), and

S(x)-b·w(1-w) = 1/2-(2+a/4)w+(3b/2+a-1)w² ≥ 0,

because the discriminant is 6-3b-a+a²/16 ≤ 0 for b ≥ 2 and a ≤ 3. The other hub-only pairs consist of two one-hub types with the hub at the same label. For a label J let the *group* at J be the set of the one-hub types with the hub at J, and let

loss(J) = (sum of w_x w_y over the unordered hub-only pairs in the group) - (sum of S(x) over the group).

So (7) gives

(8) T(T-8) ≤ Σ_J loss(J), where J runs over all labels with a non-empty group.

## 4. Structure

**4.1 Pure colours.** Two pure types with the hub in the same colour c can meet only in c, because all their other values are 0. So they have the same label in c. Call a colour c *pure* if there is a pure type with the hub in c, and let l_c be this common label. Let k be the number of pure colours.

If c is pure, then every one-hub type x with the hub in c has its hub at l_c. Indeed, let v be a pure type with the hub in c. In the other colours v has zeros, and x has no hub. So they meet in c.

**4.2 Kinds of colours.** Let c be a colour that is not pure. Look at the (1,1)-types with the hub in c, and let W_c be their total weight. We call c *empty* if there are none, *first* if all of them have their hub at one label, called J_c, and *second* if their hubs lie at two or more labels.

Let c be second. Two of these types with different hub labels do not meet in c, and neither has a hub in another colour. So they meet with a half and a half, and as each has only one half, they have the same half label. A third one differs in its hub label from one of the two. So all (1,1)-types with the hub in c have one common half label, which we call B_c. As the load of B_c is at most 1, W_c ≤ 2. For a first colour W_c ≤ H_{J_c} ≤ 1.

**4.3 Host lemma.** *Let c be second, and let B_c be a label of the colour d. Then every one-hub type with the hub in d has its hub at B_c.*

*Proof.* Let y be a one-hub type with its hub at another label of the colour d. A (1,1)-type z with the hub in c has its half at B_c. So y and z do not meet in d. In the three colours other than c and d, z has zeros and y has no hub, so they do not meet there. In c, y has no hub, so they can only meet if the label of y in c is the hub label of z. This is wrong for some z, because the hubs of these types z lie at two or more labels. ∎

We call d the *host* of c. By 4.3 the host d is pure with l_d = B_c, or first with J_d = B_c, or empty. It is not second. The load of a label K gives

(9) H_K+(1/2)·Σ W_e ≤ 1, where e runs over the second colours with B_e = K.

If c and e are second and B_c ≠ B_e are labels of the same colour d, then by 4.3 no one-hub type has its hub in d.

**4.4 The hub label of a (1,1)-type.** Let x be a (1,1)-type with the hub at K and the half at M. Every type meets x. So it has the label K, or it has a hub or a half at M, or it has a hub at one of the three zero labels of x. By (1) the weights are at most G_K, 2 and 3. So G_K ≥ T-5 = 3+d, and by (4)

(10) E_K ≥ (1-H_K)(2+2d+3H_K).

**4.5 The label l_c of a pure colour.** Every type meets a given pure type with the hub in c. So it has the label l_c, or it has a hub at one of the four zero labels of the pure type. So G at l_c is at least T-4 ≥ 4, and by (4) we have E ≥ (1-H)(4+3H) at l_c, where H = H_{l_c}. Let σ ≤ H be the total weight of the pure types with the hub in c. For μ = 4/9 their c(x) add up to at least 4/9+(5/9)σ. So

(11) Σ c(x) over these pure types, plus E at l_c, is at least (5/3)σ-f(H), where f(H) = (10/9)H-4/9-(1-H)(4+3H) = 3H²+(19/9)H-40/9.

The function f is increasing on [0,1], f(1) = 2/3, and f(H) < 0 for H ≤ h∗, where h∗ = 0.9151.

**4.6 The cost of (1,1)-types.** Let λ ≥ 0 and ζ > 0 be numbers. For a first or second colour c let w_K be the total weight of the (1,1)-types with the hub at K, and let

Φ_c = Σ (w_x-2/3)² + Σ_{x≠y} (m(x,y)-1)w_x w_y + λ·Σ_K (1-w_K) - ζW_c.

Here x and y run over the (1,1)-types with the hub in c, and K over the labels in c at which they have hubs. Let Φ_c = 0 for an empty colour. Put s = (λ+ζ)/2. We need lower bounds for Φ_c.

*A second colour, with n ≥ 2 hub labels.* Two (1,1)-types with the same hub label and the same half label have m = 2, and

(w-2/3)²+(w'-2/3)²+2ww' = (w+w'-2/3)²+4/9.

So we may replace them by one type of weight w+w', and Φ_c does not grow. In a second colour all half labels are equal. So at the end there is one type for each hub label. By convexity, with W = W_c ≤ 2,

Φ_c ≥ n(W/n-2/3)²+λ(n-W)-ζW.

For n = 2 this is 2·[(t-2/3)²+λ(1-t)-ζt] with t = W/2. The minimum over all real t is at t = 2/3+s, and it is 2·[(λ-2ζ)/3-s²]. For n ≥ 3 the expression decreases in W ≤ 2, because 2(W/n-2/3) ≤ 0. So it is at least its value at W = 2, which is

ψ(n) = 4/n-8/3+4n/9+λ(n-2)-2ζ.

It increases for n ≥ 3, and ψ(3) = λ-2ζ.

*A first colour, with q (1,1)-types of total weight W ≤ 1.* For q = 1, Φ_c ≥ (λ-2ζ)/3-s², as above. For q ≥ 2, Φ_c ≥ q(W/q-2/3)²-ζW. This decreases in W ≤ 1, because W/q ≤ 1/2. So Φ_c ≥ 1/q-4/3+4q/9-ζ ≥ 1/18-ζ.

*A first colour d together with the second colours that it hosts.* Let W > 0 be the total weight W_e of the hosted colours e. By (9), W ≤ 2 and W_d ≤ H_{J_d} ≤ 1-W/2. All terms of Φ_d other than -ζW_d are ≥ 0, so Φ_d ≥ -ζ(1-W/2). If the hosted colours have n hub labels in total, then by convexity

Φ_d+Σ_e Φ_e ≥ n(W/n-2/3)²+λ(n-W)-ζW-ζ(1-W/2) = n(W/n-2/3)²+λ(n-W)-ζ-ζW/2.

For n = 2 the minimum over W is at W = 4/3+λ+ζ/2. For n ≥ 3 the expression decreases in W, and at W = 2 it is ψ(n). If at least two colours are hosted, then n ≥ 4, and ψ(n) ≥ ψ(4) = 1/9+2λ-2ζ.

*The numbers.* We use three pairs (λ, ζ). Each number in the table is a lower bound.

| λ | ζ | second colour | first colour | first colour with one hosted colour | with two or more hosted colours |
|---|---|---|---|---|---|
| 0.136 | 0.11506 | -0.094263 | -0.0596 | -0.1199 | 0 |
| 0.2 | 0.11506 | -0.07 | -0.07 | not needed | not needed |
| 0.195 | 0.135 | -0.1045 | -0.0795 | -0.13 | 0 |

The last line is used only in Section 5.4.

## 5. Some type has no hub

Let d_0 = 0.3353. In this section we suppose that some type has no hub and that d ≥ d_0, and we derive a contradiction. So if some type has no hub, then T < 8.3353 < B.

**Types without a hub.** Let u be a type without a hub, with z zeros. Every type meets u, and u meets itself in 5-z colours. By (1),

T+(4-z)w_u ≤ Σ (H+Q) over the half labels of u + Σ H over the zero labels of u ≤ Σ (2-H) over the half labels + z.

The right side is at most 2(5-z)+z = 10-z. As T > 8, z ≤ 1. We call u *all-half* if z = 0, and *one-zero* if z = 1.

- (12) z = 0: the numbers H at the five labels of u add up to at most 2-d-4w_u.
- (13) z = 1: the numbers H at the four half labels of u add up to at most 1-d-3w_u. So w_u ≤ (1-d)/3 ≤ (1-d_0)/3 = 0.22156...

A pure type with the hub in c meets u only at its hub. So

(14) if c is a pure colour, then l_c is the label in c of every type without a hub.

**Excess.** Let μ = 4/9. The *excess* of x is c(x)-(5/3)w_x.

- *One-zero type:* a = 4 and b = 0, so the excess is 4/9-(23/9)w+3w². Divided by w this is 4/(9w)-23/9+3w, which decreases for w < 0.38. At w = (1-d_0)/3 it is 0.115061... So by (13) the excess is at least ζw with ζ = 0.11506.
- *All-half type:* the excess is 4/9-(25/9)w+4w² = 4(w-1/4)(w-4/9). It is ≥ 0 for w ≤ 1/4. It is always ≥ -w/9, because 4/9-(24/9)w+4w² = 4(w-1/3)².
- *(1,1)-type:* the excess is (w-2/3)² ≥ 0.
- *Other types:* these are the types with a hub that are neither pure nor (1,1)-types. By (6) their excess is at least γbw.

Let X = T(10-T)-(5/3)T. By (5), X is at least the sum of all excesses, all E_K, and all pair terms (m-1)w_x w_y ≥ 0. If X ≥ 0, then T ≤ 25/3 < 8+d_0, a contradiction. So we have to show X ≥ 0.

**Filling gaps.** Let 0 ≤ λ ≤ γ-ζ. Let K be a label of a colour that is not pure, and suppose that K is the hub label of a (1,1)-type. As in 4.6, w_K is the total weight of the (1,1)-types with the hub at K. Then

1-w_K = (1-H_K)+(H_K-w_K).

By (10) E_K ≥ (2+2d)(1-H_K), and this is more than λ(1-H_K) if H_K < 1. The weight H_K-w_K belongs to hubs of other types. So for a set of such labels K

(15) λ·Σ_K (1-w_K) ≤ λ·Σ_K (1-H_K) + λ·(total weight of the hubs of other types at these labels) and λ(1-H_K) ≤ E_K.

A type that has hubs at several of these labels is counted once for each of them. Its excess γbw pays for this.

### 5.1 Some all-half type u has w_u > 1/4, and there is a (1,1)-type

Let x be a (1,1)-type with the hub at K and the half at M. An all-half type can meet x only with its half at K or at M. So the total weight Y of the all-half types is at most Q_K+Q_M ≤ (2-2H_K)+2 ≤ 4. The sum of their excesses is at least -Y/9 ≥ -4/9. By (12) every label of u has H ≤ 2-d-4w_u < 1-d ≤ 0.6647.

*There is a pure colour.* By (14), H_{l_c} ≤ 0.6647 for every pure colour c. So by (11) the pure types with the hub in c, together with E at l_c, give an excess of at least -f(0.6647) > 4/9. All other excesses, except those of the all-half types, are ≥ 0. So X ≥ 0.

*There is no pure colour.* Then T = S+Y+Z+O, where S, Z and O are the total weights of the (1,1)-types, the one-zero types and the other types. Take λ = 0.2 and ζ = 0.11506, so that λ+ζ < γ. An other type has an excess of at least γbw ≥ ζw+λbw. The excesses of the (1,1)-types and their pair terms add up to at least Σ_c [Φ_c-λ·Σ_K (1-w_K)+ζW_c], over all five colours c, and Σ_c W_c = S. By (15) the terms λbw pay the part of λ·Σ(1-w_K) that comes from hubs of other types. So

X ≥ ζ(S+Z+O)-Y/9+Σ_c Φ_c+Σ_K [E_K-λ(1-H_K)],

where K runs over the hub labels of the (1,1)-types, and all brackets are ≥ 0. Now take the label K of the type x from above. We have S+Z+O = T-Y and Y ≤ 2+2(1-H_K). So

ζ(T-Y)-Y/9 ≥ ζ(T-2)-2/9-2(ζ+1/9)(1-H_K), and 2(ζ+1/9) < 0.46.

The bracket of K is at least (2+2d-0.2)(1-H_K) ≥ 0.46(1-H_K) and pays the last term. With Φ_c ≥ -0.07 from 4.6,

X ≥ ζ(6+d_0)-2/9-5·0.07 > 0.7289-0.2223-0.35 > 0.

### 5.2 All all-half types have weight ≤ 1/4

Now every type that is not pure has an excess ≥ 0. Let u be a type without a hub.

By (11) only a pure colour c with H_{l_c} > h∗ can give something negative. There are no two such colours. Indeed, by (14) both labels l_c would be labels of u. If u is all-half, this contradicts (12), because 2h∗ > 2-d_0. If u is one-zero, then by (13) its four half labels have H ≤ 1-d < h∗, and there is only one other label.

If there is no such colour, then X ≥ 0. So let c be the only one, and write H_{l_c} = 1-e. So 0 ≤ e < 1-h∗ < 0.085. The pure types with the hub in c, with E at l_c, cost at most f(1-e) ≤ 2/3. For *every* type u without a hub

(16) every label K ≠ l_c of u has H_K ≤ 2-d_0-h∗ < 0.7497.

For all-half u this is (12). If u is one-zero, l_c must be its zero label, because H_{l_c} > 1-d, and then all its other labels have H ≤ 1-d_0 = 0.6647 by (13).

*(a) c is the only pure colour.* Let c' be another pure colour. By (14) and (16), H_{l_{c'}} < 0.7497, and by (11) the colour c' gives at least -f(0.7497) > 2/3. So X ≥ 0. From now on c is the only pure colour.

*(b) No (1,1)-type has its hub at a label K ≠ l_c of a type u without a hub.* Otherwise (10) gives E_K ≥ (1-H)(2+2d+3H) with 0 ≤ H ≤ 0.7497 by (16). This is concave in H, and it is > 2/3 at both ends. So X ≥ 0.

*(c) Many other types.* Let P' be the set of the types with a positive value in the colour c at a label ≠ l_c. We show that

(17) P' has a total weight ≥ 1+d-e, and P' consists of other types without a hub at l_c.

The types with the value 0 in c meet each other in the other four colours. Restrict them to these four colours. Each of them keeps a value ≥ 1/2, and all loads stay ≤ 1. Types that become equal are replaced by one type with the sum of their weights. So we have a legal set for four colours, and its total weight is at most M(4). By Theorem 3 of [proof-cycles-four-colours.md](proof-cycles-four-colours.md), M(4) ≤ 6. The types with a hub or a half at l_c have a weight ≤ 2-H_{l_c} = 1+e. So the weight of P' is at least T-6-(1+e) = 1+d-e.

Let x be in P'. Its label in c is not l_c. So x has no hub at l_c, and by (14) it has some hub. It is not pure, since by (a) and 4.1 all pure types have their hub at l_c. Suppose that x is a (1,1)-type. Let v be a pure type with the hub in c. Then x and v do not meet in c. In the other colours v has zeros, so x has a hub there, in a colour i ≠ c. The half of x is in c. Let u be a type without a hub. By (14) its label in c is l_c, so x and u do not meet in c. In the three colours other than c and i, x has zeros and u has no hub. So they meet in i, at the hub of x. This hub label is a label ≠ l_c of u. This contradicts (b). So x is an other type.

*(d) The budget.* The types with a hub at l_c have the weight 1-e, and those with a half at l_c have a weight Q ≤ 2e. Every all-half type has a half at l_c by (14). Let S, Z and O be the total weights of the (1,1)-types, the one-zero types and the other types *without a hub at l_c*. All types that have neither a hub nor a half at l_c are counted here. So

S+Z+O ≥ T-(1-e)-2e = 7+d-e, and O ≥ A by (17), where A = 1+d-e.

Let β be the sum of b·w over the types counted in O. So β ≥ O ≥ A. Take λ = 0.136 and ζ = 0.11506, so that λ+ζ < γ. The excesses of the types counted in O add up to at least

γβ = γA+γ(β-A) ≥ γA+ζ(O-A)+λ(β-A).

The four colours c' ≠ c are not pure by (a). By 4.1 a (1,1)-type with the hub in c has its hub at l_c. So the types counted in S have their hubs in the four colours c' ≠ c, and Σ W_{c'} = S. The excesses of these types and their pair terms add up to at least Σ_{c'} [Φ_{c'}-λ·Σ_K (1-w_K)+ζW_{c'}]. By (15) the sums λ·Σ(1-w_K) are paid by the E_K at these labels K ≠ l_c, by λβ from the types counted in O, and by the other types with a hub at l_c. Such a type has b-1 ≥ 0 hubs in the colours c' ≠ c, and its own excess γbw is at least λ(b-1)w. The one-zero types give at least ζZ. Together

X ≥ -f(1-e)+γA+ζ(O-A)-λA+ζZ+ζS+Σ_{c'} Φ_{c'} = -f(1-e)+(γ-λ)A+ζ(S+Z+O-A)+Σ_{c'} Φ_{c'}.

Here S+Z+O-A ≥ 6. On [h∗,1] we have f' ≥ 6h∗+19/9 > 7, so f(1-e) ≤ 2/3-7e. And γ-λ < 7. So

(18) X ≥ -2/3+(γ-λ)(1+d_0)+6ζ+Σ_{c'} Φ_{c'} > 0.28282+Σ_{c'} Φ_{c'}.

*(e) The four colours c' ≠ c.* Suppose that c' is second and hosted by c. Then B_{c'} = l_c by 4.3, and W_{c'} ≤ 2e < 0.17 by (9). With n ≥ 2 hub labels, 4.6 gives

Φ_{c'} ≥ n(2/3-0.17/n)²-0.17ζ ≥ 2(2/3-0.085)²-0.17ζ > 0,

because n(2/3-0.17/n)² = 4n/9-0.68/3+0.0289/n increases for n ≥ 2.

If one of the four colours is empty or hosted by c, then its Φ is ≥ 0, and the other three give ≥ -3·0.094263 = -0.282789. So X > 0 by (18).

Otherwise none of the four colours is empty, and c hosts none of them. So by 4.3 every second colour is hosted by a first colour. Put every first colour together with the second colours that it hosts. By the table in 4.6, a first colour alone gives ≥ -0.0596, one with one hosted colour gives together ≥ -0.1199, and one with more hosted colours gives together ≥ 0. This is at least -0.06 per colour. So the sum is ≥ -0.24, and X > 0 by (18).

### 5.3 Some all-half type u has w_u > 1/4, and there is no (1,1)-type

Now take μ = 16/25 in (5), and compare with (8/5)T. Here c(x) = ((9b-8a)/25)w+16/25+(p-1)w², and for p ≥ 2 this is ≥ ((9b-8a)/25+(8/5)√(p-1))w.

- *All-half types:* c(x) ≥ (-8/5+16/5)w = (8/5)w.
- *One-zero types:* c(x)/w = -32/25+16/(25w)+3w decreases for w < 0.46. By (13) w < 0.2216, and so c(x)/w > 8/5.
- *Types with a hub and p ≥ 2:* c(x)-(8/5)w ≥ (9/25)bw, because (8/5)(√(p-1)-1)-(8/25)a ≥ 0. There is no (1,1)-type, and for fixed b this is concave in a. So it is enough to look at the smallest and the largest a.
- *Pure types with the hub in c:* by (14) and (12), H = H_{l_c} ≤ 1-d ≤ 0.6647. Their c(x) add up to at least 16/25+(9/25)σ. By (4), as in 4.5, E ≥ (1-H)(4+3H) at l_c. Together this is at least (8/5)σ+16/25-(31/25)H+(1-H)(4+3H) ≥ (8/5)σ+1, because the expression is concave in H and the bound holds at H = 0 and at H = 0.6647.

So all types together give at least (8/5)T, and T(10-T) ≥ (8/5)T. This gives T ≤ 8.4 and d ≤ 0.4. We need a little more.

*Claim: every colour c gives at least 0.18 more.* For a pure colour this is the last item. Let c be not pure. Then all types with a hub in c have p ≥ 2, and they give (9/25)w for each hub. So we have to show

Σ_K [E_K+(9/25)H_K] ≥ 0.18, summed over the labels K of the colour c.

All terms are ≥ 0. If some label has H ≥ 1/2, the claim is clear. So let H < 1/2 at all labels of c.

At a full label G = 2-H+I and E = (1-H)(H+2I) ≥ (H+2I)/2 by (2). So E ≥ I-H = G-2. Also E+(9/25)H ≥ 0.86H ≥ 0.86(2-G), because 2-G = H-I ≤ H.

At a label that is not full, E = H(1+μ-H)+Q(2-2H-Q)+(μ/2)Q+2I(1-H) ≥ 0.32·G. If also G ≤ 1, then 2-2H-Q ≥ 2-H-G ≥ 1/2, and so E ≥ 0.82·G.

The numbers G_K of the labels of c add up to T = 8+d. Let n be the number of full labels of c, and N the sum of G_K over the others.

- If n ≥ 5, then Σ (2-G) over the full labels is at least 10-T ≥ 1.6. (For n > 5 it is 2n-T or more.) The colour gives at least 0.86·1.6.
- If n ≤ 4 and N > 1, the colour gives at least 0.32.
- If n ≤ 4 and N ≤ 1, then Σ (G-2) over the full labels plus N is T-2n ≥ d. The colour gives at least Σ max(G-2, 0)+0.82N ≥ 0.82d ≥ 0.27.

This proves the claim. So T(10-T) ≥ (8/5)T+5·0.18, that is, T²-8.4T+0.9 ≤ 0. So T < 8.292 < 8+d_0. This is a contradiction, and Section 5 is complete. ∎

### 5.4 The number without the four-colour value

The bound M(4) ≤ 6 was used only for (17). Without it we show: *if some type has no hub, then T < 8.345.* As Sections 6 and 7 do not use M(4), this gives M(5) ≤ 8.345.

Suppose d ≥ 0.345. As d ≥ d_0, Sections 5.1 and 5.3 hold as they stand, and so do the parts of Section 5.2 before (a) and part (a) itself. Parts (b) and (c) are not needed. The bound S+Z+O ≥ 7+d-e in (d) and the use of (15) there do not depend on them. By (13), one-zero types now have w ≤ 0.655/3, and there 4/(9w)-23/9+3w > 0.135. So take ζ = 0.135 and λ = 0.195. Then λ+ζ = 0.33 < γ. As in (d), but with γβ ≥ ζO+λβ in place of the bound with A, and with f(1-e) ≤ 2/3-7e and ζ < 7,

X ≥ -f(1-e)+ζ(7+d-e)+Σ_{c'} Φ_{c'} ≥ -2/3+0.135·7.345+Σ_{c'} Φ_{c'} > 0.3249+Σ_{c'} Φ_{c'}.

Part (e) with the last line of the table in 4.6 gives Σ Φ_{c'} ≥ -3·0.1045 = -0.3135 in the first case and ≥ -4·0.0795 = -0.318 in the second. So X > 0, a contradiction. ∎

**From here on every type has a hub.** So (8) holds.

## 6. At most two pure colours: T < 8.3303

**6.1 The group at l_c for a pure colour c.** *Let g be its weight, so g ≤ H_{l_c}. Then loss(l_c) ≤ g+g²/2-1/2.*

*Proof.* The unordered pairs in the group have a weight of (g²-Σw²)/2. So the loss is at most g²/2-Σφ(x) with φ = S+w²/2. For b = 1 we have S = 1/2-w-(a/4)w+(a-1/2)w², so φ = 1/2-w+a(w²-w/4) ≥ 1/2-w-a/64 ≥ 1/2-w-1/16. The group contains a pure type, and for it φ = 1/2-w. So if the group has r types, Σφ ≥ r/2-g-(r-1)/16 ≥ 1/2-g. ∎

**6.2 The group at a label J of a colour that is not pure.** Call the group *mixed* if it consists of exactly one (1,1)-type and one (1,2)-type, and these two form a hub-only pair. In a mixed group let v_J be the weight of the (1,2)-type. In all other cases let v_J = 0. *Then*

loss(J) ≤ (1/4)·(total weight of the (1,1)-types in the group)+(1/4)·v_J.

*Proof.* The group has no pure type, so a ≥ 1. For a (1,1)-type S+w/4 = 1/2-w+w²/2 = (1-w)²/2 ≥ 0. For a ≥ 2 we have S ≥ 0, because the discriminant of S is 2-3a/2+a²/16 < 0. So the claim holds if the group has no hub-only pair. Now let there be one, so the group has r ≥ 2 types. Let g ≤ 1 be the weight of the group. As in 6.1, it is enough to show Σφ_a(w) ≥ g²/2, where

φ_1(w) = S+w²/2+w/4 = 1/2-w+w² and φ_a(w) = S+w²/2 = 1/2-(1+a/4)w+aw² for a ≥ 2,

and in a mixed group v/4 may be added on the left side.

*r ≥ 3.* We have φ_1 ≥ 1/4, and φ_a ≥ 1/2-(1+a/4)²/(4a) ≥ 7/32 for a = 2, 3, 4. So the sum is at least 21/32 > 1/2 ≥ g²/2.

*Two (1,1)-types with weights u and v, u+v = g.* The difference of the two sides is 1-g+u²+v²-g²/2 ≥ 1-g ≥ 0.

*A (1,1)-type with weight g-v and a (1,a)-type with weight v, a ≥ 2.* The difference is

1-g+g²/2-2gv+(1+a)v²-tv ≥ 1-g+g²/2-(2g+t)²/(4(1+a)),

where t = a/4 for a = 3 and 4, and t = 2/4-1/4 = 1/4 for a = 2, because then the group is mixed. The right side decreases in g on [0,1]. At g = 1 it is 5/64, 7/256 and 1/20 for a = 2, 3 and 4.

*A (1,a)-type with weight u and a (1,a')-type with weight v, a, a' ≥ 2.* We have

au²+a'v²-(au+a'v)/4 = a(u-1/8)²+a'(v-1/8)²-(a+a')/64 ≥ q(g-1/4)²-(a+a')/64 with q = aa'/(a+a').

So the difference of the two sides is at least (q-1/2)g²-(1+q/2)g+1+q/16-(a+a')/64. For a = a' = 2 this is (1-g)(1-g/2) ≥ 0. In the other five cases q > 1/2 and the discriminant is negative. ∎

**6.3 The sum over one colour.** For a colour c that is not pure let V_c be the sum of v_J over the labels J of c. Let c have a mixed group at J, with the (1,1)-type x and the (1,2)-type y. *Then all (1,1)-types with the hub in c have their hub at J.* Indeed, let z be one with another hub label. Then z meets x and y, not in c, and none of the three has a hub outside c. So the only half label of z is a half label of x and of y. But x and y meet only at J. This is a contradiction. So c is first with J_c = J, it has only this one mixed group, and W_c+V_c ≤ H_J ≤ 1.

So W_c+V_c ≤ 2 for a second colour (with V_c = 0), W_c+V_c ≤ H_{J_c} ≤ 1 for a first colour, and W_c+V_c = 0 for an empty colour. If c is pure, let g_c be the weight of the group at l_c. By 4.1 this is the only group in the colour c. So by (8), 6.1 and 6.2

(19) T(T-8) ≤ Σ_{c pure} (g_c+g_c²/2-1/2) + (1/4)·Σ_{c not pure} (W_c+V_c).

As g_c ≤ 1, a pure colour gives at most 1. A second colour gives at most 1/2 and a first colour at most 1/4.

**6.4 A colour with the second colours that it hosts.** Let s be the total weight W_e of the second colours e hosted by d. By (9), s ≤ 2.

- *d is pure.* Then g_d ≤ H_{l_d} ≤ 1-s/2. So d and the hosted colours give together at most g+g²/2-1/2+s/4 with g = 1-s/2. This is convex in s, and it is 1 at s = 0 and 0 at s = 2. So it is at most 1.
- *d is first and s > 0.* Then W_d+V_d ≤ H_{J_d} ≤ 1-s/2. So d and the hosted colours give together at most (1-s/2+s)/4 ≤ 1/2. These are at least two colours.

**6.5 No colour is empty, k ≤ 2.** By 4.3 every second colour is hosted by a pure or by a first colour. So by 6.4 the sum in (19) is at most k+(5-k)/4 ≤ 11/4.

**6.6 Some colour is empty, k ≤ 2.** An empty colour gives 0.

- k = 0: at most four other colours, and the sum is at most 4·(1/2) = 2.
- k = 1: at most 1+3·(1/2) = 5/2.
- k = 2: let i be an empty colour, and e, e' the other two colours that are not pure. If they are not both second, the sum is at most 2+1/2+1/4 = 11/4. Let both be second. If one of them is hosted by a pure colour, then by 6.4 the sum is at most 2+1/2. Otherwise both are hosted by i, because a second colour is not a host. If B_e = B_{e'}, then W_e+W_{e'} ≤ 2 by (9), and the sum is at most 2+1/2. The case B_e ≠ B_{e'} is treated in 7.3.

In all cases but the last, T(T-8) ≤ 11/4. So T ≤ 4+√18.75 < 8.3303.

## 7. Two or more pure colours

Let U be the set of the pure colours and k = |U| ≥ 2. We use the first count with μ = 4/9. The *deficit* of a type is (22/9)w-c(x). By 3.2 and (6), as 22/9-5/3 = 7/9:

- for b ≥ 2 it is ≤ 0;
- for a (1,1)-type it is (7/9)w-(w-2/3)² ≤ (7/9)w;
- for a (1,a)-type with a ≥ 2 it is ≤ κw, and κ < 7/9;
- for all pure types with the hub in c together it is at most (22/9-5/9)σ-4/9 = (17/9)σ-4/9.

An *N-type* of a colour c ∉ U is a one-hub type that has its hub in c and has no half at any label l_e, e ∈ U. Let Def_c be the sum of the deficits of the N-types of c.

**7.1.** T²-(68/9)T-(13/9)k-Σ_{c∉U} Def_c ≤ 0.

*Proof.* Let e ∈ U. By 4.1 all one-hub types with the hub in e have the hub at l_e. Together they have a deficit of at most (17/9)H_{l_e}-4/9. Let M be the total weight of the one-hub types with the hub in a colour outside U that are not N-types. Each of them has a half at some l_e with e ∈ U, so Σ_{e∈U} Q_{l_e} ≥ M. As H ≤ 1-Q/2, the one-hub types with the hub in a colour of U have together a deficit of at most (17/9)(k-M/2)-(4/9)k = (13/9)k-(17/18)M. The types counted in M have a deficit of at most (7/9)M, and 7/9 < 17/18. So all deficits together are at most (13/9)k+Σ Def_c. By (5), T(10-T) ≥ (22/9)T-(sum of the deficits). ∎

**7.2.** *Let x and y be N-types of c with different hub labels. Then they meet, with a half and a half, in a colour outside U∪{c}.*

*Proof.* They do not meet in c, and they have no other hubs. So they have a common half label K in a colour e ≠ c. Suppose e ∈ U. By the definition of N-types K ≠ l_e. Let v be a pure type with the hub in e. Its hub is at l_e, so it does not meet x or y in e. In the other colours v has zeros. So v meets x at the hub of x, and y at the hub of y. Both hubs lie in c, so both hub labels are the label of v in c. This is a contradiction. ∎

**7.3 k = 2, the case left open in 6.6.** The colours outside U are i, e and e', and i is empty. Here e and e' are second, and B_e ≠ B_{e'} are labels of i. By 4.3 no one-hub type has its hub in i, so Def_i = 0. Let y be an N-type of e. There is a (1,1)-type z with its hub in e at another label than the hub of y. They meet with a half and a half, and the only half of z is at B_e. So y has a half at B_e. So the N-types of e have a total weight ≤ 2, and Def_e ≤ 14/9. In the same way Def_{e'} ≤ 14/9. By 7.1

T²-(68/9)T-(26/9+28/9) ≤ 0, and so T < 8.29.

**7.4 k = 3.** Let 4 and 5 be the colours outside U. *We show Def_4+Def_5 ≤ 14/9+κ.* Then T²-(68/9)T-(13/3+14/9+κ) ≤ 0, and T < 8.3175.

If in each of the two colours the N-types have at most one hub label, their weight in each colour is ≤ 1, and Def_4, Def_5 ≤ 7/9. Otherwise we may assume that the N-types of 4 have at least two hub labels. By 7.2 two of them with different hub labels have a common half label in the colour 5. A type has only one label in the colour 5, and any third N-type of 4 differs in its hub label from one of the two. So all N-types of 4 have a half at one label K of the colour 5. Let n be their total weight, and let h be the total weight of the N-types of 5 with the hub at K. So n/2+h ≤ 1.

*(i) All N-types of 5 have their hub at K.* Then Def_4+Def_5 ≤ (7/9)(n+h) ≤ (7/9)(1+n/2) ≤ 14/9.

*(ii) Some N-type y of 5 has its hub at another label than K.* Let L be the label of y in the colour 4. Let z be an N-type of 4 with its hub at another label than L. Then y and z do not meet in 4. They do not meet in 5 either, because z has the label K there. So they meet in a colour of U. Neither has a hub there, so both have a half there. So z has at least two halves, one at K and one in a colour of U, and its deficit is at most κw. So with h' = total weight of the N-types of 4 with the hub at L,

Def_4 ≤ (7/9)h'+κ(n-h').

*Case 1: all N-types of 5 have one hub label.* Then Def_5 ≤ 7/9. As h' ≤ 1 and n ≤ 2, Def_4 ≤ κn+(7/9-κ)h' ≤ 7/9+κ.

*Case 2: the N-types of 5 have at least two hub labels.* By the argument above, with the colours 4 and 5 exchanged, all N-types of 5 have a half at one label of the colour 4. As y is one of them, this label is L. Let n' be their total weight, so n'/2+h' ≤ 1. Let y' be any N-type of 5 with its hub at another label than K. Its label in 4 is L. The N-types of 4 have at least two hub labels, so there is one, z, with its hub at another label than L. As before, y' and z meet in a colour of U, with a half and a half. So y' has at least two halves, one at L and one in a colour of U, and its deficit is at most κw. So Def_5 ≤ (7/9)h+κ(n'-h). With n ≤ 2-2h and n' ≤ 2-2h'

Def_4+Def_5 ≤ (7/9)(h+h')+κ(4-3(h+h')) ≤ 4κ < 14/9+κ,

because 7/9 < 3κ.

**7.5 k = 4.** Only one colour c lies outside U. By 7.2 two N-types of c cannot have different hub labels. So the N-types of c have a total weight ≤ 1. *We show Def_c ≤ 13/18.* Let q be the number of the (1,1)-types among them, and t their total weight. By convexity

Def_c ≤ (7/9)t-q(t/q-2/3)²+κ(1-t).

- q = 0: then t = 0, and the bound is κ < 13/18.
- q = 1: the maximum over t is at t = 2/3+(7/9-κ)/2, and it is less than 0.6952 < 13/18.
- q ≥ 2: the bound increases in t ≤ 1, because t/q ≤ 1/2. At t = 1 it is 7/9-(1/q-4/3+4q/9) ≤ 7/9-1/18 = 13/18.

By 7.1, with (13/9)·4+13/18 = 13/2,

T²-(68/9)T-13/2 ≤ 0, that is, T ≤ 34/9+√((34/9)²+13/2) = (68+√6730)/18 = B.

**7.6 k = 5: T ≤ 8.** For every colour c let u_c be a pure type with the hub in c, and let p(c,e) be its label in the colour e. So p(c,c) = l_c. Write c→e if e ≠ c and p(c,e) ≠ l_e. The types u_c and u_e can meet only in c or in e. If they meet in e, then p(c,e) = l_e. If they meet in c, then p(e,c) = l_c. So c→e and e→c do not both hold.

*There is a set of at most three arrows that contains an arrow of every directed cycle.* Add arrows until there is exactly one arrow between any two of the five colours. We look for an order of the five colours with at most three arrows that go backwards. The arrows that go backwards form such a set, and of these we keep only the original ones. Every colour has four arrows, so some colour has at most two arrows in, or at most two arrows out. (In fact every colour has.) Put it first or last. This costs at most two backward arrows. For the other four colours one backward arrow is enough:

- If one of the four has no arrow in from the other three, or no arrow out, put it first or last. Three colours need at most one backward arrow.
- Otherwise the arrows between the four colours are strongly connected. (If not, there would be a first and a last strong component. A strong component has one point or at least three points, so one of these two would be a single point, without an arrow in or without an arrow out.) So, as is well known, there is a directed cycle a→b→c→e→a through all four. The other two arrows are between a and c, and between b and e. After a rotation of the cycle they are a→c and b→e. The order a, b, c, e has one backward arrow, e→a.

*Every type t has a hub at one of at most eight labels:* the five labels l_c, and the labels p(c,e) of the at most three arrows c→e of the set. If the label of t is l_c in every colour c, this is clear, because t has a hub. Otherwise there is a colour c such that the label of t in c is not l_c. Then t does not meet u_c in c. So t has a hub at p(c,e) for some e ≠ c. If p(c,e) = l_e, we are done. If not, then c→e, and the label of t in e is p(c,e) ≠ l_e. Go on with e in the place of c. Either we are done at some time, or we run into a directed cycle, and t has a hub at p(c,e) for every arrow c→e of this cycle. One of these arrows is in the set.

The hubs at one label have a weight ≤ 1. So T ≤ 8. ∎

**7.7 End of the proof of Theorem 2.** The bounds are

| case | bound for T |
|---|---|
| some type has no hub (Section 5) | 8.3353 |
| every type has a hub, k ≤ 2 (Sections 6 and 7.3) | 8.3303 |
| k = 3 (7.4) | 8.3175 |
| k = 4 (7.5) | (68+√6730)/18 = 8.33536... |
| k = 5 (7.6) | 8 |

The largest one is B = (68+√6730)/18. ∎

## 8. Checking

    python3 code/cycles_five_colours.py             # a few seconds, standard library only
    python3 code/cycles_five_colours.py --faults    # every planted wrong number must be caught

The program [code/cycles_five_colours.py](code/cycles_five_colours.py) checks the numerical inequalities of Sections 3 to 7 in exact fractions. Square roots are replaced by rational bounds from both sides. It checks

- the polynomial identities of Sections 3 to 6, on grids that are large enough for their degrees;
- (6), the discriminants in 3.3 and 6.2, and the inequality for types with a hub in 5.3, for all possible numbers of hubs and halves;
- the table in 4.6, and all numbers in Section 5 at the ends of their ranges, among them (18), the two cases in (e), and the numbers of 5.4;
- the constants and the four roots in Sections 6 and 7;
- the statement on three arrows in 7.6, for all 1024 ways to direct the arrows between five colours.

It ends with exit code 0 if all checks pass, and with exit code 1 at the first check that fails. With `--faults` it changes one constant at a time a little and reports an error if this is not noticed. The narrowest places are the number 0.115061... ≥ 0.11506 before 5.1 and 0.282789 < 0.28282 in 5.2(e).

*What the program does not check.* It checks numbers only. The reasons for monotonicity, concavity and convexity, and all steps about types and labels, are in the text and have to be read. The reduction in Section 2 depends on Lemma 1 of [proof-cycles-several-even.md](proof-cycles-several-even.md), and 5.2(c) depends on Theorem 3 of [proof-cycles-four-colours.md](proof-cycles-four-colours.md) and on the computer check described there.
