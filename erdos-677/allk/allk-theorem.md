# Erdős 677 for every k: a collision forces a long prime gap

Status: hand proof, steps tested numerically and given one independent second check (re-derived with separate scripts; no error found,
three small gaps it raised are fixed below). Not peer-reviewed by a human.
Written with AI assistance. Date: 2026-12-08.

**Goal.** For all k at once, show that lcm(n+1..n+k) = lcm(m+1..m+k) with m ≥ n+k
is impossible unless n is large compared with k.

Notation: A = {n+1,…,n+k}, B = {m+1,…,m+k}, L(·) = lcm, Λ_k = lcm(1..k). A *collision* is a pair
n ≥ 0, m ≥ n+k with L(A) = L(B), k ≥ 2.

## Theorem

In any collision:

1. (size) m + k < 2.826 (n + k);
2. (no primes above) B contains no prime;
3. (small n impossible) n ≥ 5k;
4. (hole) (n, n+k] contains a real interval (x, x+h] with h ≥ k/4 and no prime in it. Hence there are
   consecutive primes p < p' with p ≤ n + 3k/4 and p' − p > k/4.

## Proof

**Lemma 1 (transfer).** A prime power q divides L(A) iff q divides an element of A. So in a collision
the prime powers having a multiple in A are exactly those having a multiple in B.

**Lemma 2.** For any block of k consecutive integers, D := product / lcm satisfies k!/Λ_k | D | k!.

(The right-hand divisibility D | k! is known: Farhi 2007, Farhi–Kane 2009, arXiv:0808.1507.)

*Proof.* Fix a prime p, E = ⌊log_p k⌋, and let N_e be the number of block elements divisible by p^e,
M the largest exponent of p in a block element. Then Σ_x v_p(x) = Σ_{e≥1} N_e. For e ≤ E,
N_e = ⌊k/p^e⌋ + δ_e with δ_e ∈ {0,1}. For e > E, p^e > k so N_e ∈ {0,1}, and N_e = 1 iff e ≤ M.
Since p^E ≤ k has a multiple in the block, M ≥ E, so Σ_{e>E} N_e = M − E. Therefore
v_p(D) = Σ_e N_e − M = v_p(k!) + Σ_{e≤E} δ_e − E, which lies in [v_p(k!) − E, v_p(k!)]. ∎

**Step 1.** In a collision, ΠB/ΠA = D(B)/D(A) ≤ Λ_k by Lemma 2. Each factor (m+j)/(n+j) ≥ (m+k)/(n+k),
so ((m+k)/(n+k))^k ≤ Λ_k = e^{ψ(k)} < e^{1.03883 k} (Rosser–Schoenfeld 1962). Hence m+k < 2.826(n+k).

**Step 2.** A prime p in B satisfies p > m ≥ n+k, so it divides no element of A; contradiction with Lemma 1.

**Step 3.** Suppose n < 5k. By Step 1, m + k < 2.826·6k, so k > m/16 and (m, m + m/16] ⊂ (m, m+k] has
no prime. But for every real x ≥ 149 there is a prime in (x, 17x/16] (computer check up to 2.1·10^6;
beyond that Schoenfeld 1976: a prime in (x, x + x/16597] for x ≥ 2010760). So m < 149, and a direct
computation finds no collision with m < 149. ∎

**Step 4.** Let p be a prime in A. By Lemma 1 it has a multiple pb in B, and b ≥ 2 because
p ≤ n+k ≤ m. So p lies in J_b := (m/b, (m+k)/b] for some b ≥ 2. These windows have length k/b ≤ k/2,
and J_{b+1} lies below J_b with a gap ((m+k)/(b+1), m/b] of length (m − bk)/(b(b+1)).

Let b₁ ≥ 2 be minimal with m/b₁ < n+k. Since m < 2.826(n+k) < 3(n+k), b₁ ∈ {2, 3}. Windows J_b with
b < b₁ lie above n+k and do not meet (n, n+k].

*Case 1: (m+k)/(b₁+1) ≤ n.* Then J_{b₁} is the only window meeting (n, n+k]. Removing it leaves two
prime-free pieces (n, m/b₁] and ((m+k)/b₁, n+k] of total length ≥ k − k/b₁ ≥ k/2, so one has length ≥ k/4.

*Case 2: (m+k)/(b₁+1) > n.* Then the whole gap ((m+k)/(b₁+1), m/b₁] lies inside (n, n+k] and is
prime-free. By Step 3, m ≥ n + k ≥ 6k, so its length is ≥ (m−2k)/6 ≥ 2k/3 if b₁ = 2 and
≥ (m−3k)/12 ≥ k/4 if b₁ = 3.

Finally, if (x, x+h] ⊂ (n, n+k] is prime-free with h ≥ k/4, take p the largest prime ≤ x and p' the
next prime: p' > x + h, so p' − p > k/4, and p ≤ x ≤ n + 3k/4. ∎

## Corollaries

- **C1 (explicit, uses verified prime-gap tables).** Every gap between consecutive primes below 4·10^18
  is at most 1476 (Oliveira e Silva–Herzog–Pardi 2014). For k ≥ 5904 the gap p' − p exceeds 1476, so
  p' > 4·10^18, hence p ≥ p₀ := the largest prime below 4·10^18, and p₀ > 3.99·10^18 by Dusart's interval result (C2).
  So for every k ≥ 5904, any collision has n + k > 3.99·10^18.
- **C2 (explicit, all large k).** Dusart 2010: for x ≥ 396738 there is a prime in (x, x + x/(25 ln²x)].
  Gaps starting below 396738 are at most 112. So for k ≥ 448 the prime p of the theorem is > 396738 and
  k/4 < p' − p ≤ p/(25 ln²p). Since x/ln²x is increasing for x > e² and p < n+k, any collision has
  n + k > 6.25 · k · ln²(n+k) ≥ 6.25 · k · ln²(6k).
- **C3 (asymptotic).** By Baker–Harman–Pintz (gaps ≤ p^0.525 for large p), for all large k any collision
  has n > k^1.9. Under Cramér's conjecture, n > exp(c √k).

The theorem says nothing for small k (for k = 5 a "gap > 1.25" is no restriction). It is complementary to
the k = 3, 4 proofs and the k = 5 bound, which handle small k and large n by Diophantine methods.

## Sharpening: using the transfer in both directions (2026-12-08)

Write I_a := (n/a, (n+k)/a] (a ≥ 1). A prime has a multiple in A iff it lies in some I_a, and a multiple
in B iff it lies in some J_b. By Lemma 1 the two unions contain the same primes, so every prime of a
window J_b must lie in some I_a (the theorem above used only the other direction).

**Theorem 2.** In any collision, one of the following holds:

- (i) J_2 = (m/2, (m+k)/2] contains no prime: a prime-free interval of length k/2 below 1.413(n+k); or
- (ii) J_3 = (m/3, (m+k)/3] contains no prime, and J_3 ⊂ [(n+k)/2, n]: a prime-free interval of
  length k/3 below n.

*Proof.* I_2 ends at (n+k)/2 ≤ m/2, so J_2 lies above every I_a with a ≥ 2. If J_2 misses I_1 it misses all
I_a, so it has no prime: (i). Otherwise m/2 < n+k and (m+k)/2 > n, i.e. 2n − k < m < 2n + 2k. Then
(m+k)/3 < (2n+3k)/3 ≤ n (as n ≥ 3k) and m/3 > (2n−k)/3 ≥ (n+k)/2 (as n ≥ 5k), so J_3 lies strictly
between I_2 and I_1, misses every I_a, and has no prime: (ii). ∎

Consequences (same sources as C1, C2):

- **C1′.** For every k ≥ 4428, any collision has n + k > 2.8·10^18. (Gap > k/3 ≥ 1476 forces a prime
  p ≥ p₀ > 3.99·10^18 with p < 1.413(n+k).)
- **C2′.** For k ≥ 336, any collision has n + k > 8.33 · k · ln²(n+k).
  (Case (i): k/2 < p/(25 ln²p) with p < 1.413(n+k); case (ii): k/3 < p/(25 ln²p) with p < n.)

Checked: the window statement of Theorem 2 in exact arithmetic on 789,282 configurations, no failure
(`code/hole3.py`). Not yet independently refereed.

## Theorem 3: many windows at once, and the full-length hole (2026-12-09)

**Remark (the simplest hole).** By item 2 of the Theorem, B = (m, m+k] itself is prime-free: a gap of more than k
between consecutive primes p ≤ m < m+k < p′. This is stronger than the k/3 and k/2 holes above and was overlooked
there.

- **C1″.** For every k ≥ 1476, any collision has n + k > 1.4·10^18. (The gap exceeds 1476, so p′ > 4·10^18, so
  m ≥ p > 3.99·10^18 as in C1, and n + k > (m+k)/2.826.)

**Theorem 3.** In a collision let J be the largest integer with 2kJ² ≤ m. Then the open interval
W = (n/(m+k), (n+k)/m) contains at most one reduced fraction a/b with b ≤ J; if it exists, b ≥ 2. Every window
J_j = (m/j, (m+k)/j] with j ≤ J and b ∤ j (every j ≤ J if there is no such fraction) contains no prime.

*Proof.* Let p be a prime in J_j, so jp ∈ B. By Lemma 1, p divides some element ip of A. From n < ip ≤ n+k and
m < jp ≤ m+k we get n/(m+k) < i/j < (n+k)/m, so i/j ∈ W. The length of W is k(n+m+k)/(m(m+k)) ≤ 2k/(m+k) < 2k/m
(using n + k ≤ m). Two distinct fractions with denominators at most J differ by at least 1/J² ≥ 2k/m, so W holds at
most one such reduced fraction a/b, and then i/j = a/b forces b | j. Since (n+k)/m ≤ 1, W ⊂ (0,1) and b ≥ 2. ∎

So a collision forces simultaneously prime-free windows J_1 (length k), and J_j for all j ≤ √(m/2k) outside one
residue class, of total length at least about (k/2)·ln √(m/2k). Theorem 2 is the case j ∈ {2, 3}. No unconditional
theorem on primes that I know of exploits the simultaneity, so the unconditional consequences are still the
single-gap ones (now with the full-length hole); heuristically (Cramér model) it is far stronger.

Checked: the window statement of Theorem 3 in exact rational arithmetic on 302,870 configurations (random k ≤ 400,
n up to 10^8, plus all small cases), no failure (`code/multiwin.py`). Not yet independently re-checked.

**Why this method stops near "gap ≈ k".** (Assessment, not a theorem.) The forced prime-free set is the
symmetric difference of the two window systems. Its pieces never exceed length k, so any argument that
uses one prime-gap bound at a time is capped at n ≈ k^1.9 unconditionally (Baker–Harman–Pintz) and
n ≈ k²/log²k under the Riemann hypothesis. There are many forced prime-free pieces (total length about
2k·log(n/k)), but the available results on how often long gaps occur (second-moment bounds for prime
gaps, as I recall them, not re-read) do not beat the single-gap bound here. Reaching n ≫ k² needs the
Diophantine side, as in the k = 3, 4, 5 work.

## What is checked, what is assumed

Checked by computer (`code/`):
- Lemma 2 for k ≤ 40, n < 3000 (`ratio.py`).
- Step 3's finite parts: last consecutive primes with p' > 17p/16 below 2.1·10^6 is p = 139; no collision
  with m < 149 (`allk_check.py`).
- Step 4 tested on 433,824 configurations satisfying only the hypotheses the proof uses
  (n ≥ 5k, n+k ≤ m, m+k < 2.826(n+k), every prime of A has a multiple in B): the k/4 hole always exists.
- Independent sanity: no collision at all for 3 ≤ k ≤ 100, n ≤ 10^7 (`hunt.py`).

Independent second check (separate scripts, 2026-12-08): no error found. It re-derived every step,
tested Step 4 as a pure interval statement in exact arithmetic on about 1.77 million configurations with no
failure, found the constant k/4 is sharp for the method (n,k,m) = (10,2,21), confirmed Step 3 is needed
(the hole claim fails without n ≥ 5k), and checked ψ(k)/k ≤ 1.038821 for k ≤ 2·10^6.

Sources re-read (2026-12-08):
- Dusart, arXiv:1002.0442, Prop. 6.8: for x > 396738 there is a prime p with x < p ≤ x(1 + 1/(25 ln²x)).
- Schoenfeld, Math. Comp. 30 (1976), abstract: (x, x + x/16597) contains a prime for x ≥ 2010760.
- Oliveira e Silva's gap page (sweet.ua.pt/tos/gaps.html): all gaps between primes below 4·10^18 computed,
  largest 1476 after 1425172824437699411 (the page says double-checked up to 4·10^17; the full range is the
  published Math. Comp. 2014 result).

- Rosser–Schoenfeld 1962 (Illinois J. Math. 6): ψ(x) ≤ 1.03883x for x > 0, maximum of ψ(x)/x at x = 113.
  Read in the TME-EMT survey (ramare-olivier.github.io/TME-EMT/Articles/Art01.html), not in the original
  paper; also checked numerically here for x ≤ 2·10^6.

Still quoted without re-reading: Baker–Harman–Pintz 2001 (used only in C3).

Literature check (2026-12-08): four web searches, the official forum thread for #677, Erdős's 1979 problem
paper and the Farhi–Kane paper turned up no result of this kind for #677. Nearest work: #678
(arXiv:2410.09138), Farhi–Kane on product/lcm, and the Erdős–Woods problem. "Not found" is not proof of
novelty; the argument is elementary and may be folklore.
