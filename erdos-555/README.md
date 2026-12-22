# Erdős problem 555: Ramsey numbers of even cycles in several colours

Let R_k(C₂ₙ) be the least N such that every colouring of the edges of the complete graph K_N with k colours has a
one-colour cycle of length 2n. [Problem 555](https://www.erdosproblems.com/555) asks for the value of R_k(C₂ₙ).

## Result

**R₄(C₆) ≤ 19.** However the 171 edges of K₁₉ are coloured with 4 colours, there is a hexagon in one colour.
With the known lower bound 18, **R₄(C₆) is 18 or 19**. The published bounds we know of are 18 ≤ R₄(C₆) ≤ 20.

This is one small case. It does not solve problem 555.

- [proof-hexagons-4-colours.md](proof-hexagons-4-colours.md): statement and computer-assisted proof
- [data/](data/): the dense graphs without a hexagon on 19 vertices, one graph per line as 19 neighbour bitmasks,
  and the lists of pairs
- [code/](code/): the programs; [results/](results/): the counts for each pair

## Check it yourself

Needs [nauty](https://pallini.di.uniroma1.it/) 2.8, a C and a C++ compiler, and Python 3.10 or newer.

    NAUTY=/path/to/nauty JOBS=4 sh verify.sh quick   # lists, lemmas, 200 random pairs: a few minutes
    NAUTY=/path/to/nauty JOBS=4 sh verify.sh         # everything: about 2.5 core-hours

The last line should be ALL CHECKS PASSED.

Not peer reviewed. Not formalised in Lean.
