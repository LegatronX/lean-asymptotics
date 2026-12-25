module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Hypotheses on the profile and their first consequences -/

open Set Filter Topology Asymptotics
noncomputable section

namespace SofteningSpring

/-- Hypothesis (H1). `φ₁` and `φ₂` are the first two derivatives of `φ` on `(0, ∞)`. -/
structure H1 (φ φ₁ φ₂ : ℝ → ℝ) (σ : ℝ) : Prop where
  cont : ContinuousOn φ (Ici 0)
  zero : φ 0 = 0
  deriv1 : ∀ t > 0, HasDerivAt φ (φ₁ t) t
  deriv2 : ∀ t > 0, HasDerivAt φ₁ (φ₂ t) t
  cont2 : ContinuousOn φ₂ (Ioi 0)
  sigma_pos : 0 < σ
  sigma_le : σ ≤ 1
  bigO : φ =O[𝓝[>] 0] fun t => t ^ σ
  bigO1 : (fun t => t * φ₁ t) =O[𝓝[>] 0] fun t => t ^ σ
  bigO2 : (fun t => t ^ 2 * φ₂ t) =O[𝓝[>] 0] fun t => t ^ σ

/-- Hypothesis (H2), with the curvature function `K`, the gauge `δ` and the constants `t₀`, `D`. -/
structure H2 (φ φ₁ φ₂ K δ : ℝ → ℝ) (t₀ D : ℝ) : Prop where
  t0_pos : 0 < t₀
  g0_pos : 0 < φ t₀
  slope_pos : ∀ t ≥ t₀, 0 < φ₁ t
  tendsto : Tendsto φ atTop atTop
  curv : ∀ t ≥ t₀, φ₂ t = K (φ t) * φ₁ t ^ 2
  delta_pos : ∀ g ≥ φ t₀, 0 < δ g
  delta_le : ∀ g ≥ φ t₀, δ g ≤ 1
  delta_anti : AntitoneOn δ (Ici (φ t₀))
  delta_lim : Tendsto δ atTop (𝓝 0)
  doubling : ∀ g ≥ φ t₀, δ g ≤ D * δ (2 * g)
  K_le : ∀ g ≥ φ t₀, |K g| ≤ δ g
  K_osc : ∀ g ≥ φ t₀, ∀ h ≥ g, |K h - K g| ≤ δ g ^ 2 * (h - g)

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

lemma H2.strictMonoOn (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) :
    StrictMonoOn φ (Ici t₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · exact h1.cont.mono (Ici_subset_Ici.2 h2.t0_pos.le)
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : t₀ < t := ht
    rw [(h1.deriv1 t (h2.t0_pos.trans ht')).deriv]
    exact h2.slope_pos t ht'.le

/-- The hypotheses persist when `t₀` is increased. -/
lemma H2.mono (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {t₁ : ℝ} (h : t₀ ≤ t₁) :
    H2 φ φ₁ φ₂ K δ t₁ D := by
  have hg : φ t₀ ≤ φ t₁ := (h2.strictMonoOn h1).monotoneOn self_mem_Ici h h
  exact
  { t0_pos := h2.t0_pos.trans_le h
    g0_pos := h2.g0_pos.trans_le hg
    slope_pos := fun t ht => h2.slope_pos t (h.trans ht)
    tendsto := h2.tendsto
    curv := fun t ht => h2.curv t (h.trans ht)
    delta_pos := fun g h' => h2.delta_pos g (hg.trans h')
    delta_le := fun g h' => h2.delta_le g (hg.trans h')
    delta_anti := h2.delta_anti.mono (Ici_subset_Ici.2 hg)
    delta_lim := h2.delta_lim
    doubling := fun g h' => h2.doubling g (hg.trans h')
    K_le := fun g h' => h2.K_le g (hg.trans h')
    K_osc := fun g h' => h2.K_osc g (hg.trans h') }

/-- One may assume `φ(t₀) ≥ 1` and `δ(φ(t₀)) ≤ 1/16`. -/
lemma H2.exists_normalized (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) :
    ∃ t₁ ≥ t₀, 1 ≤ φ t₁ ∧ δ (φ t₁) ≤ 1 / 16 := by
  have a := h2.tendsto.eventually (eventually_ge_atTop 1)
  have b := (h2.delta_lim.comp h2.tendsto).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨t, ht, h3, h4⟩ := ((eventually_ge_atTop t₀).and (a.and b)).exists
  exact ⟨t, ht, h3, h4⟩

lemma H2.one_le_D (h2 : H2 φ φ₁ φ₂ K δ t₀ D) : 1 ≤ D := by
  have hg := h2.g0_pos
  have a := h2.doubling _ le_rfl
  have b := h2.delta_pos _ (le_refl (φ t₀))
  have c : δ (2 * φ t₀) ≤ δ (φ t₀) :=
    h2.delta_anti self_mem_Ici (by simp only [mem_Ici]; linarith) (by linarith)
  have d := h2.delta_pos (2 * φ t₀) (by linarith)
  by_contra hD
  push Not at hD
  nlinarith

lemma H2.doubling_iter (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {g : ℝ} (hg : φ t₀ ≤ g) (n : ℕ) :
    δ g ≤ D ^ n * δ (2 ^ n * g) := by
  have hg0 := h2.g0_pos
  have hD := h2.one_le_D
  induction n with
  | zero => simp
  | succ n ih =>
    have h1n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have a := h2.doubling (2 ^ n * g) (by nlinarith)
    calc δ g ≤ D ^ n * δ (2 ^ n * g) := ih
      _ ≤ D ^ n * (D * δ (2 * (2 ^ n * g))) := by gcongr
      _ = _ := by rw [pow_succ, pow_succ]; ring_nf

/-- The gauge loses at most a small exponential factor going backwards. -/
lemma H2.delta_exp (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hg0 : 1 ≤ φ t₀) {c : ℝ} (hc : 0 < c) :
    ∃ C, 1 ≤ C ∧ ∀ g u, φ t₀ ≤ g → g ≤ u → δ g ≤ C * Real.exp (c * (u - g)) * δ u := by
  have hD := h2.one_le_D
  -- a polynomial bound with an integer exponent
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt D (one_lt_two (α := ℝ))
  -- `(1 + x)^N ≤ A e^(c x)`
  obtain ⟨A, hA⟩ : ∃ A, ∀ x : ℝ, 0 ≤ x → (1 + x) ^ N ≤ A * Real.exp (c * x) := by
    refine ⟨N.factorial / c ^ N * Real.exp c, fun x hx => ?_⟩
    have h := Real.pow_div_factorial_le_exp (c * (1 + x)) (by positivity) N
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    have e : Real.exp (c * (1 + x)) = Real.exp c * Real.exp (c * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [e] at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨max 1 (D * A), le_max_left _ _, fun g u hg hgu => ?_⟩
  have hg1 : 1 ≤ g := hg0.trans hg
  have hgp : 0 < g := by linarith
  have hu := h2.delta_pos u (hg.trans hgu)
  -- choose the dyadic scale
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, u ≤ 2 ^ n * g ∧ (2 : ℝ) ^ n ≤ 2 * (u / g) := by
    have h1u : 1 ≤ u / g := (one_le_div hgp).2 hgu
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h1u (one_lt_two (α := ℝ))
    refine ⟨m + 1, ?_, ?_⟩
    · rw [div_lt_iff₀ hgp] at hm2; exact hm2.le
    · rw [pow_succ]; linarith
  have hDn : D ^ n ≤ D * (1 + (u - g)) ^ N := by
    rcases n with _ | m
    · have : (1 : ℝ) ≤ (1 + (u - g)) ^ N := one_le_pow₀ (by linarith)
      simp only [pow_zero]; nlinarith
    · have h2m : (2 : ℝ) ^ m ≤ 1 + (u - g) := by
        have a : (2 : ℝ) ^ m ≤ u / g := by rw [pow_succ] at hn2; linarith
        refine a.trans ?_
        rw [div_le_iff₀ hgp]; nlinarith
      calc D ^ (m + 1) = D * D ^ m := by ring
        _ ≤ D * (2 ^ N) ^ m := by gcongr
        _ = D * (2 ^ m) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm N m]
        _ ≤ _ := by gcongr
  have hx := hA (u - g) (by linarith)
  have hδ : δ (2 ^ n * g) ≤ δ u :=
    h2.delta_anti (hg.trans hgu) ((hg.trans hgu).trans hn1) hn1
  calc δ g ≤ D ^ n * δ (2 ^ n * g) := h2.doubling_iter hg n
    _ ≤ D * (1 + (u - g)) ^ N * δ u := by
        have := h2.delta_pos (2 ^ n * g) ((hg.trans hgu).trans hn1)
        have : 0 ≤ 1 + (u - g) := by linarith
        gcongr
    _ ≤ D * (A * Real.exp (c * (u - g))) * δ u := by gcongr
    _ = D * A * Real.exp (c * (u - g)) * δ u := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- A function with nonnegative derivative on `[t, ∞)` is at least its initial value. -/
lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} {t t' : ℝ} (htt : t ≤ t')
    (hf : ∀ x ∈ Icc t t', HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Icc t t', 0 ≤ f' x) : f t ≤ f t' := by
  have h := monotoneOn_of_deriv_nonneg (convex_Icc t t')
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact h0 x (interior_subset hx))
  exact h (left_mem_Icc.2 htt) (right_mem_Icc.2 htt) htt

/-- Second-order control of the slope. -/
lemma H2.log_slope (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {t t' : ℝ}
    (ht : t₀ ≤ t) (htt : t ≤ t') :
    |Real.log (φ₁ t') - Real.log (φ₁ t) - K (φ t) * (φ t' - φ t)|
      ≤ δ (φ t) ^ 2 * (φ t' - φ t) ^ 2 / 2 ∧
    |Real.log (φ₁ t') - Real.log (φ₁ t)| ≤ δ (φ t) * (φ t' - φ t) := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hgt : φ t₀ ≤ φ t := hm self_mem_Ici ht ht
  have hlog : ∀ x ∈ Icc t t', HasDerivAt (fun x => Real.log (φ₁ x)) (K (φ x) * φ₁ x) x := by
    intro x hx
    have hx0 : t₀ ≤ x := ht.trans hx.1
    have hp := h2.slope_pos x hx0
    have h := (h1.deriv2 x (h2.t0_pos.trans_le hx0)).log hp.ne'
    rw [h2.curv x hx0] at h
    convert! h using 1; field_simp
  have hφ : ∀ x ∈ Icc t t', HasDerivAt φ (φ₁ x) x := fun x hx =>
    h1.deriv1 x (h2.t0_pos.trans_le (ht.trans hx.1))
  have hp : ∀ x ∈ Icc t t', 0 < φ₁ x := fun x hx => h2.slope_pos x (ht.trans hx.1)
  have hge : ∀ x ∈ Icc t t', φ t ≤ φ x := fun x hx => hm ht (ht.trans hx.1) hx.1
  have hq : ∀ x ∈ Icc t t', HasDerivAt (fun x => δ (φ t) ^ 2 * (φ x - φ t) ^ 2 / 2)
      (δ (φ t) ^ 2 * (φ x - φ t) * φ₁ x) x := by
    intro x hx
    have h := ((((hφ x hx).sub_const (φ t)).pow 2).const_mul (δ (φ t) ^ 2)).div_const 2
    convert! h using 1
    simp; ring
  have hl : ∀ x ∈ Icc t t', HasDerivAt (fun x => K (φ t) * (φ x - φ t)) (K (φ t) * φ₁ x) x :=
    fun x hx => ((hφ x hx).sub_const (φ t)).const_mul _
  have hd : ∀ x ∈ Icc t t', HasDerivAt (fun x => δ (φ t) * (φ x - φ t)) (δ (φ t) * φ₁ x) x :=
    fun x hx => ((hφ x hx).sub_const (φ t)).const_mul _
  constructor
  · rw [abs_le]
    constructor
    · have h := le_of_deriv_nonneg htt (fun x hx => ((hlog x hx).sub (hl x hx)).add (hq x hx))
        (fun x hx => by
          have a := (abs_le.1 (h2.K_osc _ hgt _ (hge x hx))).1
          have := hp x hx
          nlinarith)
      simp only [Pi.add_apply, Pi.sub_apply, sub_self] at h
      linarith
    · have h := le_of_deriv_nonneg htt (fun x hx => ((hq x hx).add (hl x hx)).sub (hlog x hx))
        (fun x hx => by
          have a := (abs_le.1 (h2.K_osc _ hgt _ (hge x hx))).2
          have := hp x hx
          nlinarith)
      simp only [Pi.add_apply, Pi.sub_apply, sub_self] at h
      linarith
  · have hK : ∀ x ∈ Icc t t', |K (φ x)| ≤ δ (φ t) := fun x hx =>
      (h2.K_le _ (hgt.trans (hge x hx))).trans
        (h2.delta_anti hgt (hgt.trans (hge x hx)) (hge x hx))
    rw [abs_le]
    constructor
    · have h := le_of_deriv_nonneg htt (fun x hx => (hlog x hx).add (hd x hx))
        (fun x hx => by
          have a := (abs_le.1 (hK x hx)).1
          have := hp x hx
          nlinarith)
      simp only [Pi.add_apply, sub_self] at h
      linarith
    · have h := le_of_deriv_nonneg htt (fun x hx => (hd x hx).sub (hlog x hx))
        (fun x hx => by
          have a := (abs_le.1 (hK x hx)).2
          have := hp x hx
          nlinarith)
      simp only [Pi.sub_apply, sub_self] at h
      linarith

end SofteningSpring
