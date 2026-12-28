# Erdős problem 1088, four points in the plane: 13 ≤ f₂(4) ≤ 15

Let f₂(4) be the least m such that any m points of the plane contain four points whose six pairwise distances are all
different. This is the case of four points in dimension 2 of
[Erdős problem 1088](https://www.erdosproblems.com/1088).

## Result

**Any 15 points of the plane contain four whose six pairwise distances are all different.** So 13 ≤ f₂(4) ≤ 15. The lower bound
comes from the regular 11-gon together with its centre: 12 points, among which any four repeat a distance.

- [proof-15.md](proof-15.md) ([PDF](proof-15.pdf)): the proof. Arguments by hand reduce the statement to finitely many claims, which programs check.
- [verify/](verify/): all programs, their recorded output and a [guide](verify/README.md).

Earlier versions proved [30](https://doi.org/10.5281/zenodo.25573766), [26](https://doi.org/10.5281/zenodo.25592784),
[22](https://doi.org/10.5281/zenodo.25610800), [17](https://doi.org/10.5281/zenodo.25642215) and [16](https://doi.org/10.5281/zenodo.25665460). The best bound by others that I know of is f₂(4) ≤ 280, by Yitzchak Shmalo
([repository](https://github.com/yspennstate/rainbow-distance-cube-certificates), Zenodo record 24733737).
The proof here uses the same covering idea. It adds strong bounds on how many points one line, one short arc, one circle or one small disc can carry,
and a search over the positions of two points that repeat a distance together with the ends of a longest edge.

## Correction to the proof of 26

Section 8.5 of the proof of 26 has a gap: for a few four-point shapes on the edge of a chart its computation proved nothing.
The proof of 22 closed it, and the proofs after it treat these shapes in the same way (Claim C14).

## What it rests on

- **One step is randomised.** Certain stored orders of vanishing are checked at random points modulo random primes. The proof shows
  that this check accepts a wrong order with probability at most 2⁻¹⁰¹ (Appendix A).
- **Several claims rest on a single program**, above all C15, the search in the last step, and C13 with C14; also C3, C4, C6, C7(i) and (ii), C8, C9, C10 and C12.
  For C15 a separate program checks that the closed boxes cover everything, but not that each box is closed rightly. The search was run twice, with two compilers.
  The table in Section 11 of the proof gives the details.
- **No room to spare.** The last two steps give exactly the bound that is needed.
- **Rounding.** C15 uses ordinary floating-point arithmetic with an error bound proved by hand. C3, C6, C7(ii) and C8 use floating point with a tolerance.
- **Not peer reviewed.** No human expert has read the proof yet, and it is not formalised.
- **Earlier work not consulted:** I could not check Erdős's 1975 paper, MathSciNet or zbMATH, so an earlier bound may exist there.

## Check it yourself

Python 3 with python-flint, sympy, numpy, scipy, networkx, mpmath and python-sat, and g++ with C++17 (Singular for one optional part):

    cd verify
    sh run_all.sh short      # everything except the long parts, about two hours on one core
    sh run_all.sh 13cover    # checks that the recorded lists of the long search cover everything, about an hour with three processes (unpack the lists first, see the guide)
    sh run_all.sh            # everything; the search alone takes about 17 hours of CPU time

The [guide](verify/README.md) lists what to look for in each output file, and the few tests that must end with exit status 1.

Archived on Zenodo: [doi:10.5281/zenodo.25573765](https://doi.org/10.5281/zenodo.25573765) (all versions; the archive holds the earlier versions up to 16, this one is not archived there yet).

Worked out with the help of an AI assistant.
