# The terminal velocity of a softening spring: Lean formalization

Complete Lean 4 proof, error bound included, of Theorem 1 and of the corollary on the aging spring of
*The terminal velocity of a softening spring* ([version 1.0.0](https://doi.org/10.5281/zenodo.25631199);
[latest version](https://doi.org/10.5281/zenodo.25631198)). The short Lean file archived with version 1.0.0 is a
different one: it does not cover these results.

[`Challenge.lean`](Challenge.lean) contains the definitions and the two statements; read it first.

| Article | Lean (`namespace AgingSpring`) |
| --- | --- |
| Hypotheses (H1), (H2) | `ProfileNearZero`, `ProfileAtInfinity` |
| Theorem 1 (general profile) | `terminal_velocity` |
| Corollary (aging spring, every `p > 0`) | `aging_spring` |

The formula for the aging spring was first proved by Corey Leander; see the article.

## The proof

| File (`SofteningSpring/`) | Content |
| --- | --- |
| `Hankel`, `HankelZero`, `HankelLimits`, `Bessel` | `J₀ + iY₀` from one Laplace integral: equation, limits at `0` with Euler's constant, behaviour at infinity, Wronskian |
| `Profile`, `Tail` | consequences of (H2); the remaining phase |
| `Comparison`, `Middle`, `Stages` | the time `T`; comparison functions; transport from `1/λ` to `T` |
| `Start` | the interval `[0, 1/λ]` |
| `LayerFun`, `Layer` | the layer after `T`; existence of the limit |
| `Match`, `Main`, `Final` | matching at `T`; assembly; published statements |

The proof follows the article except after time `T`, where an explicit approximate solution replaces the exact
bounded solution.

## What is not formalized

The corollary on critical couplings, the exact rate of the leading formula, the remarks, the numerical tables,
and the (classical) existence of solutions: the statements concern every solution on `[0, ∞)`.

## Build

Lean 4.37.1 and Mathlib v4.37.1:

```
lake exe cache get
lake build
```

The proofs use no `sorry` and no `native_decide`, and depend only on `propext`, `Classical.choice` and `Quot.sound`.
The two `sorry` of `Challenge.lean` are the statements to be compared with `Solution.lean`.

The Lean code was written by Claude Opus 5.6 (Anthropic) at the request of Christian Rolando, who directed the work.
License: Apache 2.0.
