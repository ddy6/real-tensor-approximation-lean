# A sharp real tensor approximation bound with one crossed channel

For arbitrary real $3\times3$ matrices $A_1,A_2,B_1,B_2,C,E$, write $X$ for a $9\times9$ matrix with row index $(i,j)$ and column index $(k,l)$. For $1\le i,j,k,l\le 3$, put

$$
X_{ij,kl}=\sum_{s=1}^{2} A_s(i,j) B_s(k,l) + C(i,l) E(j,k).
$$

**The infimum of the squared Frobenius error $\lVert I_9-X\rVert_F^2$ is three.** No choice of these six matrices attains it. Equivalently, over nonzero $X$ the supremum of $(\operatorname{tr} X)^2/\lVert X\rVert_F^2$ is six and is not attained. The factors are real, with no bound on their norms.

[Main theorem](ATG/Shared/Nonattainment.lean#L29) · [Channel definitions](ATG/Channels.lean#L52) · [Statement and audit](Audit.lean)

## Reading the formalization

The sum of the two ordinary terms ranges over all real matrices of rank at most two. [Channels](ATG/Channels.lean) proves this equivalence and relates the trace ratio to the objective $F$. [Energy](ATG/Energy.lean) identifies the sum of squares of the entries and gives the identity

$$
9-\lVert I_9-X\rVert_F^2=2\operatorname{tr}X-\lVert X\rVert_F^2.
$$

Optimizing the right-hand side over scalar multiples of a nonzero $X$ gives the trace ratio above. The family is closed under this rescaling. [Approximation](ATG/Approximation.lean) gives the relation between the supremum and the infimum in the original channel variables.

1. [ThreeLower](ATG/ThreeLower.lean) uses an explicit family approaching six.
2. [Unrestricted](ATG/Shared/Unrestricted.lean) establishes the matching upper bound.
3. [TightCut](ATG/Shared/TightCut.lean) and [StrictScore](ATG/Shared/StrictScore.lean) rule out equality. [Nonattainment](ATG/Shared/Nonattainment.lean) collects the conclusions in `ATG.three_complete`.

[Audit.lean](Audit.lean#L12) combines this theorem with `ATG.F_channel_ratios` to state both extrema and the two strict inequalities directly for the channel model. The Lean indices start at zero. Supporting files include bounds in other dimensions and results on exact recovery.

## Reproduction

Use Lean 4.24.0 and the dependency revisions in `lake-manifest.json`. With elan installed, run the following from the directory containing `lakefile.toml`.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The audit checks the axiom dependencies of declarations in the 108 imported proof modules and the entry point. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The check concerns the formal statements and relies on the pinned Lean toolchain and its dependencies.

## Related work

[Naslund, Problem 12](https://arxiv.org/pdf/1701.04475#page=8) asks about the width required for an exact crossing. See [Singh](https://github.com/Arth-Singh/crossing-lower-bounds) and [Bulgaru](https://hexagonmath.org/2612.00814v4) for exact rank bounds and [Schlesinger’s Lean development](https://github.com/cslib-community/cslib-frontier/blob/57deffba5aa1438aa6968467c097315681bf5033/CslibFrontier/Foundations/LinearAlgebra/Matrix/PartialTransposeCrossing.lean) for related formal results. Singh also gives a limiting construction at side four with widths $(3,3)$ and zero limiting error. Here the limiting squared error is positive at side three and widths $(2,1)$.

[Zhu, Ren and Liu, Eq. (6.7) and Section 6.6](https://arxiv.org/pdf/2612.31998v1#page=26) treat the singular-value reduction and squared correlation under prescribed rank budgets. [Feng, Proposition A.1](https://arxiv.org/pdf/2612.21913v1#page=133) gives the value four with one term on each cut in dimensions at least two. Related formulations include the overlap problem in [Denker et al.](https://arxiv.org/pdf/2608.23399#page=5) and the shared layout for two targets in [Gao, Theorem 16](https://arxiv.org/pdf/2612.37997v1#page=57). For nonattainment in a different tensor approximation problem, see [de Silva and Lim](https://doi.org/10.1137/06066518X).

## Research direction and provenance

Research director and depositor · [D. D. Yandell](https://orcid.org/0000-0002-9169-3871) · [GitHub](https://github.com/ddy6)

At the project director’s request, generative language models used through OpenAI Codex developed the mathematical argument, wrote the Lean proofs and prepared the documentation and automated checks. The formalization is available for independent review. No claim of first discovery or independent expert validation is made.

## License

The original material in this proof package is distributed under the [Apache License 2.0](LICENSE). Lean, Mathlib and the other dependencies retain their respective licenses.
