# Erdős problem 1088, four points in the plane: 13 ≤ f₂(4) ≤ 26

Let f₂(4) be the least m such that any m points of the plane contain four points whose six pairwise distances are all
different. This is the case of four points in dimension 2 of
[Erdős problem 1088](https://www.erdosproblems.com/1088).

## Result

**Any 26 points of the plane contain four whose six pairwise distances are all different.** So 13 ≤ f₂(4) ≤ 26. The lower bound
comes from the regular 11-gon together with its centre: 12 points, among which any four repeat a distance.

- [proof-26.md](proof-26.md) ([PDF](proof-26.pdf)): the proof. Arguments by hand reduce the statement to finitely many claims, which programs check.
- [verify/](verify/): all programs, their recorded output and a [guide](verify/README.md).

An earlier version proved 30; it is [version 1 on Zenodo](https://doi.org/10.5281/zenodo.25573766). The best bound by others that I know of is
f₂(4) ≤ 280, by Yitzchak Shmalo ([repository](https://github.com/yspennstate/rainbow-distance-cube-certificates), Zenodo record 24733737).
The proof here uses the same covering idea and adds strong bounds on how many points one line, one short arc or one circle can carry,
and a search relative to a longest edge.

## Correction (2026-12-24)

Section 8.5 of the proof has a gap. The program for Claim C9 divides by powers of U near the edge U = 0 of a chart, which is right only
for U > 0, and a few four-point shapes of the claim lie on such an edge: the symmetric shape with arc 150° and t = 1/5, and the two curves
L(1+t)/2 = 2π/3 (symmetric) and L(1−t) = 2π/3 (the second asymmetric shape). For these shapes the published run proves nothing.
Separate programs have since checked all of them (the single shape exactly, the curves by interval arithmetic), and they give fewer than 26 points,
so the bound 26 stands. These programs are not in `verify/` yet; they will come with the next version, together with the corrected text.
Also, `fdeg.h` cuts off multiplicities at 250 without a warning. This affects one chart; the maxima quoted in Appendix A are unchanged without the cut-off.

## What it rests on

- **One step is randomised.** Certain stored orders of vanishing are checked at random points modulo random primes. The proof shows
  that this check accepts a wrong order with probability at most 2⁻⁸⁰ (Appendix A).
- **Several claims rest on a single program:** C6, C7, C9 (main part), C12, C13(ii), C14 and C15. The others have two programs.
- **Rounding in Claims C10, C14 and C16** is covered by paddings of the comparisons; the rounding error is estimated, not bounded by a proof.
- **A SAT solver** is used in Claim C15, without a proof certificate.
- **Not peer reviewed.** No human expert has read the proof yet, and it is not formalised.
- **Earlier work not consulted:** I could not check Erdős's 1975 paper, MathSciNet or zbMATH, so an earlier bound may exist there.

## Check it yourself

Python 3 with python-flint, sympy, numpy, scipy, networkx, mpmath and python-sat, and g++ with C++17:

    cd verify
    sh run_all.sh short      # everything except the long parts, 30 to 45 minutes on one core
    sh run_all.sh            # everything, about 6.5 hours on one core

Each line printed should say `exit 0`, except the tests with a wrong rule planted on purpose (`planted` in the name), which should say `exit 1`.
The [guide](verify/README.md) lists what to look for in each output file.

Archived on Zenodo: [doi:10.5281/zenodo.25573765](https://doi.org/10.5281/zenodo.25573765) (all versions; version 2, this one, is [doi:10.5281/zenodo.25592784](https://doi.org/10.5281/zenodo.25592784)).

Worked out with the help of an AI assistant.
