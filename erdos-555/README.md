# Erdős problem 555: Ramsey numbers of even cycles in several colours

Let R_k(C₂ₙ) be the least N such that every colouring of the edges of the complete graph K_N with k colours has a
one-colour cycle of length 2n. [Problem 555](https://www.erdosproblems.com/555) asks for the value of R_k(C₂ₙ).

## Result

**R₄(C₆) ≤ 19.** However the 171 edges of K₁₉ are coloured with 4 colours, there is a hexagon in one colour.
With the known lower bound 18, **R₄(C₆) is 18 or 19**. The published bounds we know of are 18 ≤ R₄(C₆) ≤ 20.

**R(C₆, C₆, C₆, C₄) ≤ 19 and R(C₆, C₆, C₄, C₄) ≤ 19.** The same holds when one or two of the four colours have to avoid
quadrilaterals C₄ instead of hexagons. Both numbers are **18 or 19**; the published bounds we know of are 18 and 20.

**R(C₄, C₈, C₈) = 13.** With three colours, one avoiding C₄ and two avoiding C₈, the edges of K₁₂ can be coloured and those
of K₁₃ cannot. We know of no published value for this number.

**R(C₆, C₆, C₈) = 13 and R(C₆, C₈, C₈) = 15.** Two more exact values with three colours, again with no published value known
to us.

**General upper bounds for quadrilaterals.** For loops of length 4 and k colours:

- **R_k(C₄) ≤ k² + k + 1 − ⌊√(k/6)⌋ for every even k ≥ 54**
- **R_k(C₄) ≤ k² + k for every odd k ≥ 5**
- **for every t there is k₀(t) with R_k(C₄) ≤ k² + k + 1 − t for all k ≥ k₀(t)**, odd or even; k₀(t) is not explicit

The upper bounds we know of before these are k² + k + 1 for every k ≥ 2 (Chung 1974, Irving 1974) and k² + k − 1 for even
k ≥ 6 (Li and Lin 2025).

The numbers above are small cases, and all but R₄(C₆) are mixed relatives of the problem. The general bounds are upper bounds
only. None of this solves problem 555.

- [proof-quadrilaterals-even.md](proof-quadrilaterals-even.md), [proof-quadrilaterals-odd.md](proof-quadrilaterals-odd.md),
  [proof-quadrilaterals-large.md](proof-quadrilaterals-large.md): the three general bounds, each proved by hand
- [paper.pdf](paper.pdf): the six small cases in one paper, without the general bounds
- [proof-hexagons-4-colours.md](proof-hexagons-4-colours.md): statement and computer-assisted proof
- [proof-hexagons-and-quadrilaterals.md](proof-hexagons-and-quadrilaterals.md): the two mixed cases
- [proof-4-8-8.md](proof-4-8-8.md): the exact value R(C₄, C₈, C₈) = 13
- [proof-6-8.md](proof-6-8.md): the exact values R(C₆, C₆, C₈) = 13 and R(C₆, C₈, C₈) = 15
- [data/](data/): the dense graphs without a hexagon on 19 vertices, one graph per line as 19 neighbour bitmasks,
  and the lists of pairs; for the three-colour values, the colourings and the graphs used in the proofs
- [code/](code/): the programs; [results/](results/): the counts for each pair

## Check it yourself

The general bounds need no computer. This section is about the small cases.

Needs [nauty](https://pallini.di.uniroma1.it/) 2.8, a C and a C++ compiler, and Python 3.10 or newer.

    NAUTY=/path/to/nauty JOBS=4 sh verify.sh quick   # lists, lemmas, 200 random pairs: a few minutes
    NAUTY=/path/to/nauty JOBS=4 sh verify.sh         # everything: about 2.5 core-hours

For the mixed cases, use `verify-mixed.sh` in the same way (full run: about 2.5 core-hours). For R(C₄, C₈, C₈) = 13, use
`verify-4-8-8.sh` (about half a core-hour; also needs python-sat). For R(C₆, C₆, C₈) = 13 and
R(C₆, C₈, C₈) = 15, use `verify-6-8.sh` (about 3 core-hours; with the argument `first`, only the first of the two).

The last line should be ALL CHECKS PASSED.

Not peer reviewed. Not formalised in Lean.
