# Long even cycles in five or more colours: at most (2k-33/25)n

*Stronger results claimed earlier.* C. Qiao, Z. Lu and Q. Ying, [A Finite Model for the Multicolor Ramsey Numbers of Long Even Cycles and Paths](https://github.com/Conrules/four-vertex-paths-in-partitionable-graphs/tree/main/21-long-cycles-paths), posted on 22 December 2026, before this page, state the factor 2(k-1) for 5 ≤ k ≤ 19, a factor below 2(k-1)+1/4 for every k ≥ 20, and the exact five-colour values for long cycles. This covers every bound for five or more colours on this page. We learned of it on 31 December 2026 and have not checked its proof. The proof here is independent of theirs.

Worked out with the help of an AI assistant. No human expert has read this proof yet.

*Smaller factors for every k ≥ 5 are on the pages [proof-cycles-five-or-more-colours-2.md](proof-cycles-five-or-more-colours-2.md) and [proof-cycles-five-or-more-colours-3.md](proof-cycles-five-or-more-colours-3.md). We keep the proof below because it is a different one.*

## 1. Results

R_k(C_{2n}) is the least N such that every colouring of the edges of the complete graph K_N with k colours contains a cycle C_{2n} with 2n edges, all of one colour. Here k is fixed and n is large.

**Theorem 1.** For every fixed k ≥ 5, R_k(C_{2n}) ≤ (2k-33/25)·n+o(n) as n → ∞.

**Theorem 2.** For 5 ≤ k ≤ 18, R_k(C_{2n}) ≤ (k-1+√(k²-k+1))·n+o(n) as n → ∞.

For k ≤ 18 Theorem 2 is stronger. For k = 5 the page [proof-cycles-five-colours.md](proof-cycles-five-colours.md) has the still smaller factor (68+√6730)/18 < 8.3354, with a longer proof that also uses the four-colour value, which rests on a computer check. The proof here does not need that value. Some examples:

| k | factor in Theorem 2 | 2k-33/25 | 2k-1 | lower bound 2k-2 |
|---|---|---|---|---|
| 5 | 4+√21 < 8.583 (8.3354 on the page for five colours) | 8.68 | 9 | 8 |
| 6 | 5+√31 < 10.568 | 10.68 | 11 | 10 |
| 7 | 6+√43 < 12.558 | 12.68 | 13 | 12 |
| 18 | 17+√307 < 34.522 | 34.68 | 35 | 34 |

The same bounds hold for the path P_{2n} with 2n points, because C_{2n} contains it.

The proof is by hand, apart from arithmetic with fractions for the finitely many values 5 ≤ k ≤ 37. The program [code/cycles_five_or_more_colours.py](code/cycles_five_or_more_colours.py) does this arithmetic exactly. The case k ≥ 38 is done by hand for all k at once.

**What was known.**

- *Upper bounds.* T. Łuczak, M. Simonovits and J. Skokan (On the multi-colored Ramsey numbers of cycles, J. Graph Theory 69, 2012) proved R_k(C_{2n}) ≤ 2kn+o(n). G. Sárközy (On the multi-colored Ramsey numbers of paths and even cycles, Electron. J. Combin. 23, 2016) improved the factor 2k a little, E. Davies, M. Jenssen and B. Roberts (Multicolour Ramsey numbers of paths and even cycles, European J. Combin. 63, 2017) to 2k-1/2, and C. Knierim and P. Su (Improved bounds on the multicolor Ramsey numbers of paths and even cycles, Electron. J. Combin. 26(1), 2019, P1.26, arXiv 1801.04128) to 2k-1, for k ≥ 4. (They state the bounds for a cycle with n points, so their factors are half of these.)
- *A small gain.* The page [proof-cycles-even-colours.md](proof-cycles-even-colours.md) has the factor 2k-1-δ_k with a positive δ_k that tends to 0 as k grows. For k ≥ 5 the bound here is better: the factor is smaller than 2k-1 by at least 8/25 for every k.
- *Lower bound.* R_k(C_{2n}) ≥ 2(k-1)(n-1)+2 (Sun Yongqi, Yang Yuansheng, Xu Feng and Li Bingxi, New lower bounds on the multicolor Ramsey numbers R_r(C_{2m}), Graphs Combin. 22, 2006). It is conjectured that this is asymptotically right, that is, R_k(C_{2n}) = 2(k-1)n+o(n) (stated for paths in arXiv 2611.15376, Section 5). (Added on 1 January 2027: this is false for every sufficiently large number of colours, see [proof-cycles-many-colours.md](proof-cycles-many-colours.md).)
- *Three and four colours.* The factor is 4 for k = 3 (A. Figaj and T. Łuczak, 2007). For k = 4 the factor 6 was claimed on 6 December 2026 by C. Qiao, Z. Lu and Q. Ying ([The Asymptotic Four-Colour Ramsey Number of Even Cycles](https://github.com/Conrules/the-asymptotic-four-colour-ramsey-number-of-even-cycles)); our own proof is on the page [proof-cycles-four-colours.md](proof-cycles-four-colours.md).
- Apart from our pages on a small gain and on five colours, we found no bound below (2k-1)n for any k ≥ 5. Our search was short, and we cannot exclude that something is known.

**What we do not claim.**

- We do not have the asymptotic value for any k ≥ 5. The lower bound 2k-2 and our upper bounds do not meet.
- 33/25 is not claimed to be the best number that this method can give.
- There is no explicit n and no estimate of the error term o(n), because the reduction uses the regularity lemma.
- Nothing is claimed here for k ≤ 4.

## 2. Types and the reduction

**Definitions.** Let k be the number of colours. A *type* x gives every colour a *label* and a *value* 0, 1/2 or 1, with at least one value ≥ 1/2. A value 1 is a *hub* of the type, 1/2 a *half*, 0 a *zero*. Two types *meet* in a colour if they have the same label there and their values there add up to at least 1. A finite set P of types is *legal* if any two different types of P meet in at least one colour. (Every type meets itself, namely in the colours in which it has a hub or a half.) Labels of different colours have nothing to do with each other.

Weights w_x ≥ 0 are *allowed* if for every label of every colour the *load*, the sum of w_x·(value of x) over the types x with this label, is at most 1. Let T = Σ w_x, and let M(k) be the supremum of T over all legal sets and all allowed weights.

**Theorem 3.** M(k) ≤ 2k-33/25 for every k ≥ 5, and M(k) ≤ k-1+√(k²-k+1) for 5 ≤ k ≤ 18.

**Theorem 3 implies Theorems 1 and 2.** A *fractional cover* of a graph gives every point a number ≥ 0 such that the two numbers at every edge add up to at least 1, and ν∗ is the least possible sum. It is well known that a cover with sum ν∗ can be chosen with values in {0, 1/2, 1}. A *k-system of capacity ν* is a finite set of points in which every pair of different points has exactly one of k colours, such that ν∗(K) ≤ ν for every component K of the graph of the pairs of one colour. (A component may be a single point; then ν∗ = 0.)

*Every k-system of capacity ν > 0 has at most M(k)·ν+1 points.* For every component K of every colour choose a cover with values in {0, 1/2, 1} and the sum ν∗(K). Give each point z the type which has, in every colour, the component of z as label and the value of the cover at z. The pair of two different points y, z has some colour. In this colour they have the same label, and their values add up to at least 1, so their types meet in it. This also holds if the two types are equal. So at most one point has only zeros. Leave it out. The types of the other points form a legal set. Give each type the number of its points divided by ν as weight. Every load is at most ν∗(K)/ν ≤ 1 for a component K. So the number of these points is at most M(k)·ν.

Lemma 1 of the page [proof-cycles-several-even.md](proof-cycles-several-even.md), without odd colours (r = 0), says: if for every ε' > 0 all k-systems of sufficiently large capacity ν have at most (B+ε')ν points, then R_k(C_{2n}) ≤ (B+ε)n for every ε > 0 and all large n. Its proof uses the regularity lemma and connected matchings, a method of Łuczak. We use it with the two bounds of Theorem 3 as B. The condition holds, because M(k)·ν+1 ≤ (B+ε')ν for ν ≥ 1/ε'. ∎

The rest of this page proves Theorem 3. It uses only one standard fact: a linear function on a bounded polyhedron that is not empty has its maximum at a vertex.

**A vertex.** Fix a legal set P. Every type has a value ≥ 1/2, so every allowed weight is at most 2, and the allowed weights form a bounded polyhedron. Take allowed weights at a vertex with T as large as possible, and delete the types of weight 0. The set stays legal, and T and the loads do not change. A label is *full* if its load is 1. At a vertex the conditions that hold with equality determine the weights. So with N positive weights at least N of the conditions "load ≤ 1" hold with equality. So

(V) #P ≤ (number of full labels).

From now on all weights are positive. It is enough to bound this T.

**Notation.** The type x has b hubs and a halves, p = a+b ≥ 1, and w is its weight. We call it a (b,a)-type. A (1,0)-type is *pure*. At a label L let H, Q and I be the weights of the types that have there a hub, a half or a zero. So H+Q/2 ≤ 1. Let m(x,y) be the number of colours in which x and y meet, and h(x,y) the number of colours in which they have the same label and both have a hub. So m(x,y) ≥ h(x,y), and m(x,y) ≥ 1. Sums over x ≠ y run over ordered pairs.

## 3. Common facts

**3.1. Counting pairs.** The ordered pairs (x, y), also with x = y, that meet at the label L have the total weight H²+2HQ+2HI+Q² = 2(H+Q+I)-D_L, where

D_L = H(2-H)+Q(2-2H-Q)+2I(1-H) ≥ H(2-H) ≥ H.

The sum of H+Q+I over all labels is kT, because each type has one label in each colour. A type meets itself in p colours. So Σ_{x,y} m(x,y)w_x w_y = 2kT-Σ_L D_L, and the left side is T²+Σ_x (p-1)w²+Σ_{x≠y} (m(x,y)-1)w_x w_y. This gives

(1) T(2k-T) = Σ_L D_L+Σ_x (p-1)w²+Σ_{x≠y} (m-1)w_x w_y, and here m-1 ≥ 0.

**3.2. Types without a hub.** Let u be a type of P without a hub, with z zeros. All types meet u, and u meets itself in k-z colours. In a colour in which u has a half, the types that meet u weigh H+Q ≤ 2-H. In a colour in which u has a zero, they weigh H ≤ 1. So

T+(k-1-z)w_u ≤ Σ_{halves of u} (2-H)+Σ_{zeros of u} H ≤ 2k-z.

So if T > 2k-2, then z ≤ 1. If T > 2k-1-g with 0 < g < 1, then

(2) w_u < (1+g)/(k-1) for z = 0, and w_u < g/(k-2) for z = 1.

The sum of H over the k labels of u is at most 2k-T if z ≤ 1. For z = 0 this is the inequality above. For z = 1 let H_0 belong to the zero. Then the sum is at most 2(k-1)-T+2H_0 ≤ 2k-T. So this sum is less than 2 if T > 2k-2.

**3.3. Pure types.** Two pure types with their hub in the same colour c can meet only in c. So all pure types with hub in c have the same label there, called l_c. If there are such types, we call the colour c *pure*. A pure type with hub in c meets another type only at l_c or in a colour in which the other type has a hub. So

- a type whose only hub is in a pure colour c has this hub at l_c;
- a type without a hub has the label l_c in every pure colour c.

**3.4. The first count.** Let 0 < μ < 1. Put R_L = (1-μ)H-(μ/2)Q+μ if L is full, and R_L = (1-μ)H-(μ/2)Q otherwise. At a full label Q = 2-2H and so R_L = H. At other labels R_L ≤ H. So D_L ≥ R_L. The sum of all R_L is Σ_x ((1-μ)b-(μ/2)a)w plus μ times the number of full labels. With (1) and (V) we get

(3) T(2k-T) ≥ Σ_x c(x), where c(x) = ((1-μ)b-(μ/2)a)w+μ+(p-1)w².

Let ρ ≥ 1, and suppose that c(x) ≥ ρw for every type of P that is not pure. The pure types with hub in a colour c have a total weight σ ≤ H(l_c) ≤ 1. Together they give at least μ+(1-μ)σ = ρσ-(ρ-1)σ+μ(1-σ) ≥ ρσ-(ρ-1)H(l_c). So

(4) T²-(2k-ρ)T-K ≤ 0 with K = (ρ-1)·Σ_{c pure} H(l_c).

The last sum is at most k. If P has a type without a hub and T > 2k-2, the sum is less than 2, by 3.2 and 3.3.

*How to test c(x) ≥ ρw.* For a type with a hub and p ≥ 2 the inequality between the two means gives

c(x)/w ≥ G(b,a) = (1-μ)b-(μ/2)a+2√(μ(p-1)).

G is concave. The region b ≥ 1, a ≥ 0, 2 ≤ a+b ≤ k is a polygon with the corners (1,1), (1,k-1), (2,0) and (k,0). So it is enough to test G ≥ ρ at these four points. For a type without a hub c(x)/w = μ/w+(a-1)w-μa/2, where a = k-z.

**3.5. The root.** Let 0 < g < ρ-1 and K > 0. If (2k-1-g)(ρ-1-g) > K, then T²-(2k-ρ)T-K > 0 for all T ≥ 2k-1-g. Indeed, T(T-2k+ρ) grows with T there. For K = k(ρ-1) the condition says

(5) k(ρ-1-2g) > (1+g)(ρ-1-g).

## 4. The case 5 ≤ k ≤ 18

Let g = k-√(k²-k+1) and T* = 2k-1-g = k-1+√(k²-k+1). Here 0.417 < g < 0.479. Suppose that T > T*. Then T > 2k-2.

**4.1. There is a type without a hub.** Let μ = 4/9, and let ρ = 14/9 for k = 5, ρ = 1.648 for k = 6 and ρ = 5/3 for k ≥ 7.

*Types with a hub, p ≥ 2.* We have G(1,a) = 5/9-2a/9+(4/3)√a. This is 5/3 for a = 1 and for a = 25, so it is at least 5/3 for a = k-1 ≤ 17. Also G(2,0) = 22/9 and G(k,0) = 5k/9+(4/3)√(k-1) are greater than 5/3.

*Types without a hub, z = 0.* For k = 5 and k = 6 we use c/w ≥ (4/3)√(k-1)-2k/9. This is 14/9 for k = 5, and more than 1.648 for k = 6. For k ≥ 7, (2) gives w < 1.5/(k-1), and this is at most √(μ/(k-1)). Up to there c/w decreases in w. So c/w ≥ μ(k-1)/1.5+1.5-μk/2 = 2k/27+65/54 ≥ 93/54 > 5/3.

*Types without a hub, z = 1.* By (2) w < 0.5/(k-2) ≤ √(μ/(k-2)). So c/w ≥ (8/9)(k-2)+1/2-(2/9)(k-1) > 2.27.

So (4) holds with K = 2(ρ-1). But (2k-1-g)(ρ-1-g) > 2(ρ-1): the left side is greater than 1.18 for k = 5, 2.2 for k = 6 and 2.3 for k ≥ 7, and the right side is 10/9, 1.296 and 4/3. By 3.5 this is a contradiction.

**4.2. Every type has a hub: the second count.** We have Σ_L H = Σ_x b·w and Σ_L H² = Σ_x b·w²+Σ_{x≠y} h(x,y)w_x w_y. Use (1) twice: once with D_L ≥ 2H-H² at all labels, and once with D_L ≥ 1-(1-H)² at the full labels and D_L ≥ 0 at the others. At a full label (1-H)²/2 = Q²/8 ≤ Q/4, and there are at least #P full labels. So the mean of the two inequalities, minus 2T, is

(6) T(2k-2-T) ≥ Σ_x S(x)+Σ_{x≠y} (m-1-h/2)w_x w_y, where S(x) = 1/2+(b-2)w+(a-1+b/2)w²-(a/4)w.

If m > h, or if m = h ≥ 2, then m-1-h/2 ≥ 0. The remaining pairs have m = h = 1. We call them *hub pairs*: they meet only once, hub to hub. In (6) a hub pair {x, y} costs w_x w_y.

*Types with b ≥ 2 pay for all hub pairs that contain them.* At each of the b hub labels of x the other types with a hub weigh at most 1-w. So the hub pairs with x cost at most bw(1-w). Now

S(x)-bw(1-w) = 1/2-(2+a/4)w+(3b/2+a-1)w².

The discriminant is 6-3b-a+a²/16. For b = 2 this is a(a-16)/16 ≤ 0, because a ≤ k-2 ≤ 16. For b ≥ 3 it is at most a(a-16)/16-3 < 0, because a ≤ 15. So S(x)-bw(1-w) ≥ 0.

What is left are the types with b = 1. For a label J let loss(J) be the cost of the hub pairs between types with b = 1 and hub at J, minus the sum of S over these types. Then (6) gives T(T-(2k-2)) ≤ Σ_J loss(J), where J runs over the labels at which a type with b = 1 has its hub. Let g_J ≤ 1 be the weight of these types. The hub pairs cost at most (g_J²-Σw²)/2. So

loss(J) ≤ g_J²/2-Σφ with φ = S+w²/2 = 1/2-(1+a/4)w+aw².

*J in a colour c that is not pure.* Then a ≥ 1 for all these types. As g_J² ≤ g_J, we have loss(J) ≤ -Σ(φ-w/2), and φ-w/2 = 1/2-(3/2+a/4)w+aw².

- For 2 ≤ a ≤ 17 the discriminant is (a-2)(a-18)/16 ≤ 0. So φ-w/2 ≥ 0.
- For a = 1 we have φ-w/2 = 1/2-(7/4)w+w² ≥ -0.34w, because 1.41² < 2.

So loss(J) is at most 0.34 times the weight of the (1,1)-types with hub at J.

*The (1,1)-types with hub in c weigh at most 2.* If all their hubs are at one label, they weigh at most 1. Otherwise take two of them with different hub labels. They do not meet in c, so they meet half to half, and they have their half at the same label. A third (1,1)-type with hub in c has another hub label than one of these two, so it has its half at the same label too. So all these types have a half at one common label, and its load is at most 1.

So all labels J in the colour c together give at most 0.68.

*J in a pure colour c.* By 3.3, J = l_c is the only label in c. As w²-w/4 ≥ -1/64, we have φ ≥ 1/2-w-a/64. Let r be the number of the types in question. At least one of them is pure, and a ≤ 17 for the others. So Σφ ≥ r/2-g_J-17(r-1)/64 ≥ 1/2-g_J, and loss(J) ≤ g_J²/2+g_J-1/2 ≤ 1.

So every colour gives at most 1, and T(T-(2k-2)) ≤ k. This means T ≤ k-1+√((k-1)²+k) = T*, a contradiction. This proves the second part of Theorem 3. ∎

**The first part for 5 ≤ k ≤ 18.** The inequality k-1+√(k²-k+1) ≤ 2k-33/25 says k²-k+1 ≤ (k-0.32)², that is, 0.36k ≥ 0.8976. This holds for k ≥ 3. ∎

## 5. The case 19 ≤ k ≤ 37

Let g = 8/25, and suppose that T > 2k-1-g = 2k-33/25. We use the first count 3.4 with these numbers:

| k | μ | ρ |
|---|---|---|
| 19 to 26 | 4/9 | 5/3 |
| 27 to 30 | 39/100 | 1663/1000 |
| 31 to 34 | 7/20 | 1658/1000 |
| 35, 36 | 33/100 | 1653/1000 |
| 37 | 163/500 | 661/400 |

- *Types with a hub, p ≥ 2.* G(b,a) ≥ ρ at the four corners of 3.4.
- *Types without a hub.* For z = 0, (2) gives w < 1.32/(k-1), and this is at most √(μ/(k-1)). So c/w ≥ μ(k-1)/1.32+1.32-μk/2 > ρ. For z = 1, (2) gives w < 0.32/(k-2) ≤ √(μ/(k-2)). So c/w ≥ μ(k-2)/0.32+0.32-μ(k-1)/2 > ρ.
- *Root.* (5) holds. In each row the smallest k is the hardest one. The two sides of (5) are there 0.506 > 0.458 (k = 19), 0.621 > 0.453 (k = 27), 0.558 > 0.447 (k = 31), 0.455 > 0.440 (k = 35) and 0.462 > 0.439 (k = 37). (Here the left sides are rounded down and the right sides up.)

The program tests all this for each of the 19 values of k in exact arithmetic, and it tests G ≥ ρ at all pairs (b,a) and not only at the corners. So (4) holds with K ≤ k(ρ-1), and this contradicts 3.5. ∎

## 6. The case k ≥ 38: the third count

Let g = 8/25, and suppose that T > 2k-1-g = 2k-33/25. Put

μ = 3/(2(k-1)), θ = 1-μ/2 = 1-3/(4(k-1)), ρ = 8259/5000 = 1.6518.

By (V), #P is at most the sum of all loads, which is Σ_x w(b+a/2). So μ·Σ_x (1-w(b+a/2)) ≤ 0. We add this to (1), with D_L ≥ H(2-H):

(7) T(2k-T) ≥ Σ_L H(2-H)+Σ_x e(x)+Σ_{x≠y} (m-1)w_x w_y, where e(x) = (p-1)w²+μ(1-w(b+a/2)).

**6.1. Types without a hub: e(x) ≥ ρw.** By 3.2, a is k or k-1. We have e/w ≥ 2√(μ(a-1))-μa/2.

- a = k: this is √6-(3/4)k/(k-1). It grows with k, and for k = 38 it is more than 2.449-0.771 > ρ.
- a = k-1: this is √6·√(1-1/(k-1))-3/4. It grows with k, and for k = 38 it is more than 2.449·0.9863-0.75 > 1.665 > ρ.

**6.2. Types with b ≥ 2: e(x) ≥ ρ(1-b/2)w.** We have e/w-ρ(1-b/2) ≥ 2√(μ(p-1))-μ(b+a/2)+ρ(b-2)/2. This is concave in (b,a), so it is enough to look at the corners (2,0), (2,k-2) and (k,0) of the region b ≥ 2, a ≥ 0, a+b ≤ k. There the right side is

- 2√μ-2μ > 0, as μ < 1;
- √6-(3/4)(k+2)/(k-1) > 0;
- √6-(3/2)k/(k-1)+ρ(k-2)/2 > 0.

**6.3. Types with b = 1.** For a label L let A_L be the set of the types with b = 1 and hub at L. Such a type is *thin* if wa ≤ 2, and *fat* if wa > 2. Let α and f be the weights of the thin and of the fat types of A_L, and let β be the weight of the types with b ≥ 2 and a hub at L. So H = α+f+β ≤ 1. For a label M let m_L(M) be the weight of the thin types of A_L that have a half at M, and let o_L = Σ_M m_L(M)². So o_L is the sum of w_x w_y·(number of common labels at which both have a half) over all ordered pairs x, y of thin types of A_L, also with x = y. For x = y this number is a = p-1. For x ≠ y it is at most m(x,y)-1, because x and y also meet at L.

*Thin types.* As w ≤ 1 and wa ≤ 2, we have 1-w-wa/2+w²a/2 = (1-w)(1-wa/2) ≥ 0. So μ(1-w-wa/2) ≥ -(μ/2)aw². So the thin types of A_L, together with the pairs among them in (7), give at least o_L-(μ/2)Σaw² ≥ θo_L.

*Fat types.* Here w > 2/a ≥ 2/(k-1) > μ/2. So

e(x) = aw²-μaw/2+μ-μw = (aw-2)(w-μ/2)+(2-μ)w ≥ (2-μ)w = 2θw.

The other pairs in (7) give terms ≥ 0, and we drop them. For a type with b ≥ 2 we share the amount ρ(b/2)w equally among its b hub labels. So (7), 6.1 and 6.2 give

(8) T(2k-T)-ρT ≥ Σ_L Γ_L, where Γ_L = H(2-H)+θo_L+2θf-ρ(α+f+β/2).

**6.4. One label.** *(N) If o_L ≥ α², then Γ_L ≥ 0. (C) In any case Γ_L ≥ -(ρ-1).*

*Proof.* If we move weight from f to β and keep α and H, then Γ_L changes at the rate ρ/2-2θ < 0. So we may assume f = 0 and H = α+β. For fixed α and o_L, Γ_L is then concave in β. So we may assume β = 0 or β = 1-α.

(N) We may replace o_L by α². For β = 0 we get α(2-ρ-(1-θ)α) ≥ 0, because α ≤ 1 and ρ ≤ 1+θ. For β = 1-α we get 1+θα²-ρ(1+α)/2. This is ≥ 0 for all α if ρ²/4 ≤ 4θ(1-ρ/2), that is, if ρ² ≤ 8θ(2-ρ). Here ρ² < 2.72845 and 8(2-ρ) = 2.7856, and θ ≥ 1-3/148 > 0.97972. As 2.7856·0.97972 > 2.7291, this holds.

(C) We may replace o_L by 0. For β = 0 we get Γ_L+ρ-1 = (1-α)(α+ρ-1) ≥ 0. For β = 1-α we get Γ_L+ρ-1 = ρ(1-α)/2 ≥ 0. ∎

**6.5. In each colour at most one label L has o_L < α_L².** Let L and K be two different labels of a colour c with α_L, α_K > 0. A thin type of A_L and a thin type of A_K have their only hubs at different labels of c. So they do not meet in c, and in another colour they can meet only half to half. So

α_L α_K ≤ Σ_M m_L(M)m_K(M) ≤ √(o_L o_K).

So o_L < α_L² and o_K < α_K² are not both true. A label with α_L = 0 has o_L = 0 = α_L². ∎

**6.6. The end.** By 6.4 and 6.5 the labels of each colour together give at least -(ρ-1) in (8). So T²-(2k-ρ)T-k(ρ-1) ≤ 0. But (5) holds: ρ-1-2g = 0.0118, so the left side of (5) is at least 38·0.0118 = 0.4484, and the right side is 1.32·0.3318 < 0.438. By 3.5 this contradicts T > 2k-33/25. ∎

Sections 4, 5 and 6 treat 5 ≤ k ≤ 18, 19 ≤ k ≤ 37 and k ≥ 38. So Theorem 3 is proved for every k ≥ 5. ∎

## 7. The program

    python3 code/cycles_five_or_more_colours.py             all checks, less than two minutes
    python3 code/cycles_five_or_more_colours.py --faults    every planted fault must be caught

The program uses fractions only, and it compares square roots by squaring. It ends with exit code 0 if all checks pass, and with 1 if one fails.

- *Part 1 belongs to the proof.* It is the arithmetic of Sections 4 and 5 for each k from 5 to 37, the constants of Section 6 at k = 38, and the test that the three ranges join. For k > 38 the inequalities of Section 6 follow from those at k = 38, because each of them gets weaker as k grows.
- *Not checked by the program:* the steps about types and labels, the reasons for concavity and monotonicity, and the reduction in Section 2. They are in the text and have to be read.
- *Part 2 is a test and not a part of the proof.* It builds random legal sets for 5, 6, 7, 8 and 12 colours, many of them from parts of affine planes, computes exact vertex weights, and tests the statements of Sections 3 to 6 that hold without the assumption that T is large. (For 6.4 it uses ρ = 3/2, because the ρ of Section 6 fits only for large k.) Among them are (V), (1), (3), (6), (7), (8), 3.2, 3.3, the losses in 4.2, 6.4 and 6.5.
- *Planted faults.* Eight changes must all be noticed: six in Part 1, for example a wrong ρ, Section 4 for k = 19, or Section 6 for k = 37, and two in Part 2, a wrong D_L and a bound on the losses that is too small.

This text has not been peer reviewed, and no human expert has read it.
