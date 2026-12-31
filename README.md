# Five Binary Qubit Measurements: Exact Vector Threshold and Optimizers in Lean 4

**Amos J. Maley** · Software supplement to [Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates](https://doi.org/10.5281/zenodo.25574378).

This package proves the exact five-setting vector maximum and classifies every maximizing tuple. For five vectors in real three-space, maximize the sum of their lengths subject to the condition that every signed sum has norm at most one. In the paper's normalization the white-noise threshold is the reciprocal of this maximum.

## Theorems

The names below are in `QubitSettings`. Import `QubitMeasurements` to load all of them.

| Lean declaration | Result |
|---|---|
| [`R_five_exact`](lean/QubitMeasurements/Five.lean) | `R 5 = Five.value`, with a matching feasible witness and global bound. |
| [`R_five_squared_greatest`](lean/QubitMeasurements/FiveRoot/Value.lean) | The square of the maximum is the greatest real root of the degree-11 polynomial. |
| [`R_five`](lean/QubitMeasurements/FiveRoot/Value.lean) | The maximum itself is the greatest real root of Nechita and Laurent's original degree-22 polynomial. |
| [`R_five_optimizers`](lean/QubitMeasurements/FiveOrbit.lean) | Feasibility and equality hold exactly for the witness orbit under one common orthogonal transformation, setting permutations and independent signs. |

[Root](lean/QubitMeasurements/Five/Root.lean) selects the exact geometric parameter from equation (1.2). [Witness](lean/QubitMeasurements/Five/Witness.lean) defines the tuple and value. The upper bound uses the eight contacts and three-term decomposition of §5 at a selected optimizer. The optimizer classification separately covers every maximizer.

This package formalizes the vector statements of Theorem 1.1. The paper explains the measurement interpretation. A proof for arbitrary binary effects is outside this package.

## Reproduce the checks

Use Git and [elan](https://lean-lang.org/install/). The pins in `lean/` select Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Keep the committed `lake-manifest.json`. From an extracted archive, start at the package root and skip the clone step.

```sh
git clone --branch v1.0.0 https://github.com/somamaley-ux/qubit-five-setting-threshold-lean.git
cd qubit-five-setting-threshold-lean
sha256sum -c SHA256SUMS
cd lean
lean --version
lake exe cache get
lake build
```

### Audit

```sh
lake env lean QubitMeasurements/Audit.lean
lake env leanchecker -v QubitMeasurements.Five
lake env leanchecker -v QubitMeasurements.FiveRoot.Value
lake env leanchecker -v QubitMeasurements.FiveOrbit
```

[Audit.lean](lean/QubitMeasurements/Audit.lean) checks the main results, including the signed-sum constraint written out explicitly. Each axiom report for these theorems should contain only `propext`, `Classical.choice` and `Quot.sound`. The additional `leanchecker` commands replay declarations against their imports using Lean's kernel. They require no separate verifier installation.

## Attribution and license

Amos J. Maley is the author of the five-setting contribution. The [upstream Lean project](https://github.com/inechita/maximally-incompatible-dichotomic-qubit-measurements/tree/e199bf0aa60b2232de5bb1f2b813313bcf6ba0d6) by Ion Nechita and Monique Laurent supplies the problem, the vector definitions, the earlier values and the cut-polytope proofs. See [their paper](https://arxiv.org/abs/2612.36545). The repository keeps the source dependencies needed to check this result. In particular, the six-setting value and its checked tables are inputs. No certificate generator or numerical solver is required.

The code is distributed under [Apache-2.0](LICENSE), following the upstream project. [NOTICE](NOTICE) identifies the inherited files and changes. The linked article is a separate publication.
