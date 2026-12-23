# Erdős problem 1088, four points in the plane: 13 ≤ f₂(4) ≤ 30

Let f₂(4) be the least m such that any m points of the plane contain four points whose six pairwise distances are all
different. This is the case of four points in dimension 2 of
[Erdős problem 1088](https://www.erdosproblems.com/1088).

## Result

**Any 30 points of the plane contain four whose six pairwise distances are all different.** So 13 ≤ f₂(4) ≤ 30. The lower bound
comes from the regular 11-gon together with its centre: 12 points, among which any four repeat a distance.

- [proof-30.md](proof-30.md) ([PDF](proof-30.pdf)): the proof. Arguments by hand reduce the statement to finitely many claims, which programs check.
- [verify/](verify/): all programs, their recorded output and a [guide](verify/README.md).

The best earlier bound I know of is f₂(4) ≤ 280, by Yitzchak Shmalo
([repository](https://github.com/yspennstate/rainbow-distance-cube-certificates), Zenodo record 24733737). The proof here uses
the same covering idea and adds strong bounds on how many points one line or one short arc can carry.

## What it rests on

- **One step is randomised.** Certain stored orders of vanishing are checked at random points modulo random primes. The proof shows
  that this check accepts a wrong order with probability at most 2⁻⁸⁰ (Appendix A).
- **Two parts rest on a single program:** the main part of Claim C9, and Claim C10 on one very short range of angles. The other claims
  are each checked by two separate programs; for C3 to C8 one of the two is rigorous and the other is a check.
- **Rounding in Claim C10** is covered by a padding of 10⁻⁷; the rounding error is estimated, not bounded by a proof.
- **Not peer reviewed.** No human expert has read the proof yet, and it is not formalised.
- **Earlier work not consulted:** I could not check Erdős's 1975 paper, MathSciNet or zbMATH, so an earlier bound may exist there.

## Check it yourself

Python 3 with python-flint, sympy, numpy, scipy, networkx and mpmath, and g++ with C++17:

    cd verify
    sh run_all.sh 1 2 3 4 5 6 8 9 10     # without the main part of Claim C9, about 15 minutes on one core
    sh run_all.sh                        # everything, about 4 hours 15 minutes on one core

Each line printed should say `exit 0`; the [guide](verify/README.md) lists what to look for in each output file.

Archived on Zenodo: [doi:10.5281/zenodo.25573765](https://doi.org/10.5281/zenodo.25573765) (all versions; version 1 is [doi:10.5281/zenodo.25573766](https://doi.org/10.5281/zenodo.25573766)).

Worked out with the help of an AI assistant.
