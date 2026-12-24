# Erdős problem 1088, four points in the plane: 13 ≤ f₂(4) ≤ 22

Let f₂(4) be the least m such that any m points of the plane contain four points whose six pairwise distances are all
different. This is the case of four points in dimension 2 of
[Erdős problem 1088](https://www.erdosproblems.com/1088).

## Result

**Any 22 points of the plane contain four whose six pairwise distances are all different.** So 13 ≤ f₂(4) ≤ 22. The lower bound
comes from the regular 11-gon together with its centre: 12 points, among which any four repeat a distance.

- [proof-22.md](proof-22.md) ([PDF](proof-22.pdf)): the proof. Arguments by hand reduce the statement to finitely many claims, which programs check.
- [verify/](verify/): all programs, their recorded output and a [guide](verify/README.md).

Earlier versions proved [30](https://doi.org/10.5281/zenodo.25573766) and [26](https://doi.org/10.5281/zenodo.25592784). The best bound by others that I know of is
f₂(4) ≤ 280, by Yitzchak Shmalo ([repository](https://github.com/yspennstate/rainbow-distance-cube-certificates), Zenodo record 24733737).
The proof here uses the same covering idea and adds strong bounds on how many points one line, one short arc or one circle can carry,
and a count of coincidences of distances relative to a longest edge.

## Correction to the proof of 26

Section 8.5 of the proof of 26 has a gap. Its program divides by powers of U near the edge U = 0 of a chart, which is right only for U > 0,
and a few four-point shapes lie on such an edge, so for these shapes the run proved nothing. The new proof treats them separately (Claim C18).
Also, `fdeg.h` cut off multiplicities at 250 without a warning. The new version has no such limit. The bound 26 is not affected; it also follows from the new proof.

## What it rests on

- **One step is randomised.** Certain stored orders of vanishing are checked at random points modulo random primes. The proof shows
  that this check accepts a wrong order with probability at most 2⁻¹⁰⁴ (Appendix A).
- **Several claims rest on a single program**, above all C19 (the last step) and C17 with C18; also C3, C6(i), C7, C8, C11, and C12 and C13 on short intervals.
  The table in Section 11 of the proof gives the details.
- **Rounding.** C19 uses ordinary floating-point arithmetic with an error bound proved by hand. In C14 and C15, which only give a second derivation, the rounding error is estimated.
- **Not peer reviewed.** No human expert has read the proof yet, and it is not formalised.
- **Earlier work not consulted:** I could not check Erdős's 1975 paper, MathSciNet or zbMATH, so an earlier bound may exist there.

## Check it yourself

Python 3 with python-flint, sympy, numpy, scipy, networkx and mpmath, and g++ with C++17:

    cd verify
    sh run_all.sh short      # everything except the long parts, about 75 minutes on one core
    sh run_all.sh            # everything, about 7 hours on one core

Each line printed should say `exit 0`, except the tests with a wrong rule planted on purpose (`planted` in the name) and `11b_families`, which should say `exit 1`.
The [guide](verify/README.md) lists what to look for in each output file.

Archived on Zenodo: [doi:10.5281/zenodo.25573765](https://doi.org/10.5281/zenodo.25573765) (all versions; this one is [version 3](https://doi.org/10.5281/zenodo.25610800)).

Worked out with the help of an AI assistant.
