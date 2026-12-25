module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

/-! # The terminal velocity of a softening spring: statements

For `x'' + lam² e^(-2φ(t)) x = 0`, `x(0) = a`, `x'(0) = lam b`, with a profile `φ → ∞`, the
velocity `x'(t)` has a limit as `t → ∞`. Theorem 1 gives this limit as `lam → ∞`, with its first
correction and an error bound, for a class of profiles. The corollary is the generalized aging
spring `x'' + e^(-ε t^p) x = 0` as `ε → 0`, for every fixed `p > 0`.

The two `sorry` below are the challenge; the proofs are in `Solution.lean`. -/

open Set Filter Topology MeasureTheory Asymptotics
noncomputable section

namespace AgingSpring

/-- Hypothesis (H1): behaviour of the profile `φ` near `t = 0`. -/
structure ProfileNearZero (φ : ℝ → ℝ) (σ : ℝ) : Prop where
  continuousOn : ContinuousOn φ (Ici 0)
  contDiffOn : ContDiffOn ℝ 2 φ (Ioi 0)
  map_zero : φ 0 = 0
  sigma_pos : 0 < σ
  sigma_le_one : σ ≤ 1
  isBigO_zero : φ =O[𝓝[>] 0] fun t => t ^ σ
  isBigO_one : (fun t => t * deriv φ t) =O[𝓝[>] 0] fun t => t ^ σ
  isBigO_two : (fun t => t ^ 2 * deriv (deriv φ) t) =O[𝓝[>] 0] fun t => t ^ σ

/-- Hypothesis (H2): behaviour of `φ` at infinity, with curvature function `K` and gauge `δ`. -/
structure ProfileAtInfinity (φ K δ : ℝ → ℝ) (t₀ D : ℝ) : Prop where
  t₀_pos : 0 < t₀
  deriv_pos : ∀ t ≥ t₀, 0 < deriv φ t
  tendsto : Tendsto φ atTop atTop
  curvature : ∀ t ≥ t₀, deriv (deriv φ) t / deriv φ t ^ 2 = K (φ t)
  gauge_mem : ∀ g ≥ φ t₀, δ g ∈ Ioc (0 : ℝ) 1
  gauge_antitone : AntitoneOn δ (Ici (φ t₀))
  gauge_tendsto : Tendsto δ atTop (𝓝 0)
  gauge_doubling : ∀ g ≥ φ t₀, δ g ≤ D * δ (2 * g)
  curvature_le : ∀ g ≥ φ t₀, |K g| ≤ δ g
  curvature_osc : ∀ g ≥ φ t₀, ∀ h ≥ g, |K h - K g| ≤ δ g ^ 2 * (h - g)

/-- `x` solves `x'' + q x = 0` on `[0, ∞)`, with `x(0) = a`, `x'(0) = b`; `x'` is its derivative
(one-sided at `0`). -/
structure IsMotion (q : ℝ → ℝ) (a b : ℝ) (x x' : ℝ → ℝ) : Prop where
  deriv_x : ∀ t ≥ 0, HasDerivWithinAt x (x' t) (Ici 0) t
  deriv_x' : ∀ t ≥ 0, HasDerivWithinAt x' (-(q t * x t)) (Ici 0) t
  init_x : x 0 = a
  init_x' : x' 0 = b

/-- The constant `A = (1 + γ - log 2)/2`. -/
def constA : ℝ := (1 + Real.eulerMascheroniConstant - Real.log 2) / 2

/-- The bracket `(1 + Aκ)(b cos θ - a sin θ)`, `θ = Φ - π/4 + πκ/4`. -/
def bracket (Φ κ a b : ℝ) : ℝ :=
  (1 + constA * κ) * (b * Real.cos (Φ - Real.pi / 4 + Real.pi * κ / 4)
    - a * Real.sin (Φ - Real.pi / 4 + Real.pi * κ / 4))

/-- **Theorem 1.** Terminal velocity for a general profile. For large `lam`, `T lam` is the largest
root of `φ'(T) = lam e^(-φ(T))`, and every solution of `x'' + lam² e^(-2φ) x = 0`, `x(0) = a`,
`x'(0) = lam b` has a limiting velocity, given by the formula with an error at most
`C δ(φ(T))² (|a| + |b|)` times the scale `√(2 lam φ'(T)/π)`; `C` does not depend on `a, b`. -/
theorem terminal_velocity {φ K δ : ℝ → ℝ} {σ t₀ D : ℝ}
    (h1 : ProfileNearZero φ σ) (h2 : ProfileAtInfinity φ K δ t₀ D) :
    IntegrableOn (fun t => Real.exp (-φ t)) (Ioi 0) ∧
    ∃ T : ℝ → ℝ, Tendsto T atTop atTop ∧ Tendsto (fun lam => φ (T lam)) atTop atTop ∧
    ∃ C > 0, ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      IsGreatest {t | 0 < t ∧ deriv φ t = lam * Real.exp (-φ t)} (T lam) ∧ t₀ ≤ T lam ∧
      ∀ (a b : ℝ) (x x' : ℝ → ℝ),
        IsMotion (fun t => lam ^ 2 * Real.exp (-2 * φ t)) a (lam * b) x x' →
        ∃ v, Tendsto x' atTop (𝓝 v) ∧
          |v - Real.sqrt (2 * lam * deriv φ (T lam) / Real.pi)
              * bracket (lam * ∫ t in Ioi 0, Real.exp (-φ t))
                  (deriv (deriv φ) (T lam) / deriv φ (T lam) ^ 2) a b|
            ≤ C * Real.sqrt (2 * lam * deriv φ (T lam) / Real.pi)
                * (δ (φ (T lam)) ^ 2 * (|a| + |b|)) := by
  sorry

/-- **Corollary (aging spring).** For `x'' + e^(-ε t^p) x = 0`, `x(0) = a`, `x'(0) = b`, and `ε`
small: `u ε` is the largest root of the displayed equation, `u ε → ∞`, and the limiting velocity is
given with an error at most `C u⁻² (|a| + |b|)` times the scale `√(2/(π e^u))`; `C` does not depend
on `a, b`. -/
theorem aging_spring {p : ℝ} (hp : 0 < p) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) atTop ∧ ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsGreatest {w | 0 < w ∧ w + (1 - 1 / p) * Real.log w
        = 1 / p * Real.log (2 / ε) - Real.log p} (u ε) ∧
      ∀ (a b : ℝ) (x x' : ℝ → ℝ), IsMotion (fun t => Real.exp (-(ε * t ^ p))) a b x x' →
        ∃ v, Tendsto x' atTop (𝓝 v) ∧
          |v - Real.sqrt (2 / (Real.pi * Real.exp (u ε)))
              * bracket ((2 / ε) ^ (1 / p) * Real.Gamma (1 + 1 / p)) ((1 - 1 / p) / u ε) a b|
            ≤ C * Real.sqrt (2 / (Real.pi * Real.exp (u ε)))
                * ((u ε)⁻¹ ^ 2 * (|a| + |b|)) := by
  sorry

end AgingSpring
