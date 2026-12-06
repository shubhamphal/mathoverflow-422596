# Minimal Zero-Entropy Strongly Mixing Subshifts of Near-Linear Word Complexity (MathOverflow 422596)

Lean 4 formalization and companion AMS LaTeX paper resolving [MathOverflow question 422596](https://mathoverflow.net/questions/422596) (*Construction of minimal zero entropy measure-theoretically strong mixing subshift?*, posed by Ronnie Pavlov on May 15, 2022).

## Main Results

We introduce the explicit *dual-block minimal elevated staircase* subshift `dualBlockSubshift P` on `Int -> Bool`, built from coupled block pairs `(B_n, B'_n)` with `|B'_n| = |B_n| + 1` and single-transition spacers `S_{n, j} = B_{m_n}^{2 a_n - j} ++ (B'_{m_n})^{a_n + j}` of exact unit-step length `a_n (3 |B_{m_n}| + 1) + j`. All 17 exported theorems live in `Mathoverflow422596.lean` under the namespace `Mathoverflow422596`:

- **General dual-block dynamics and grammar complexity** (`dualBlockSubshift_strictlyErgodic_and_mixing`, `dualBlockSubshift_wordComplexity_le`, `dualBlockSubshift_language_eq_stage`, and supporting implications `isWeaklyMixing_of_isStronglyMixing`, `isTotallyErgodic_of_isStronglyMixing`, `measure_pos_of_isMinimalSubshift`, `isTopologicallyMixing_of_minimal_stronglyMixing`, `noAtoms_of_stronglyMixing`): every admissible schedule `P` yields an uncountable, uniformly recurrent, topologically minimal, uniquely ergodic (strictly ergodic), topologically strongly and weakly mixing binary subshift whose unique shift-invariant Borel probability measure is measure-theoretically strongly and weakly mixing, totally ergodic, non-atomic, and fully supported, with an explicit linear-in-`q` word-complexity upper bound and exact finite-stage language stabilization at `dualBlockA P (2 * n + 3)` when `P.m k = k / 2`.
- **Explicit computable near-linear subshift** (`canonicalSubshift_main`, `canonicalDecide_iff`, `canonicalDecide_primrec_and_computable`): the parameter-free subshift `canonicalSubshift` satisfies all dynamical properties above with zero topological entropy, primitive recursive and Turing computable language decision procedure `canonicalDecide`, and word complexity `p(q) <= C * q * log q * (log (log (log q)))^2` for all `q >= 16` (so `sum 1 / p(q) = +infty` and `p(q) = o(q * log q * (log (log q))^eps)` for every `eps > 0`).
- **Prescribed near-linear and subsequence envelopes** (`exists_minimal_stronglyMixing_of_factorial_summable`, `exists_minimal_stronglyMixing_of_summable_inv`, `exists_minimal_stronglyMixing_subsequence_arbitrary_superlinear`): realizes `p_X(q) = o(f(q))` for every eventually positive `f` with `f(q) / q` eventually nondecreasing and `sum n! / f(n!) < infty` (in particular whenever `sum 1 / f(q) < infty`), and realizes `p_X(q_k) = o(f(q_k))` along a strictly increasing sequence for every superlinear `f(q) / q -> +infty` without monotonicity or summability hypotheses. Realizing every arbitrarily slow superlinear `f(q) / q -> +infty` uniformly for all `q` in the minimal strongly mixing class remains open.
- **Companion superlinear lower bound and combined theorem** (`wordComplexity_superlinear_of_stronglyMixing`, `wordComplexity_superlinear_of_minimal_stronglyMixing`, `mathoverflow_422596`): gives a self-contained formalization of the universal lower bound `p_X(q) / q -> +infty` for binary subshifts carrying a non-Dirac shift-invariant strongly mixing Borel probability measure (due to Ferenczi 1996 and Creutz 2026) and packages all four parts in purely intrinsic subshift terms.

## Repository Layout

- `Mathoverflow422596.lean` -- complete self-contained Lean 4 development (41 public definitions and structures, 17 exported theorems, zero `sorry`, zero custom axioms).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution separation and configuration for independent kernel and comparator verification across all 17 theorems (axioms restricted to `propext`, `Quot.sound`, and `Classical.choice`).
- `paper/mathoverflow_422596.tex`, `paper/mathoverflow_422596.pdf` -- companion 38-page AMS LaTeX paper.
- `formalization.yaml` -- structured metadata for the [Palomar formalization registry](https://submit.palomar-registry.org/).

## Verification

With Lean `v4.35.0-rc2` (see `lean-toolchain`) and `lake`:

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Challenge.lean Solution.lean Mathoverflow422596.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (see `LICENSE`).
