module

public import SofteningSpring.Profile
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # The time `T` and the remaining phase -/

open Set Filter Topology MeasureTheory
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

/-- Second-order Taylor bound for the exponential, valid everywhere. -/
lemma abs_exp_sub_le (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
    Nat.cast_one, div_one, zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have e : Complex.exp x - (1 + x) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by push_cast; ring
  rwa [e, Complex.norm_real, Real.norm_eq_abs] at h

lemma sq_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 512 * Real.exp (y / 16) := by
  have h := Real.pow_div_factorial_le_exp (y / 16) (by positivity) 2
  norm_num [Nat.factorial] at h
  nlinarith

lemma tendsto_exp_neg_mul (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {c : ℝ} (hc : 0 < c) (g : ℝ) :
    Tendsto (fun s => Real.exp (-(c * (φ s - g)))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  exact ((tendsto_atTop_add_const_right _ (-g) h2.tendsto)).const_mul_atTop hc

/-- `∫ φ' e^(-c(φ - g)) = 1/c`, the basic change of variable. -/
lemma integral_slope_exp (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {c t : ℝ} (hc : 0 < c)
    (ht : t₀ ≤ t) :
    IntegrableOn (fun s => φ₁ s * Real.exp (-(c * (φ s - φ t)))) (Ioi t) ∧
    ∫ s in Ioi t, φ₁ s * Real.exp (-(c * (φ s - φ t))) = 1 / c := by
  have hd : ∀ s ∈ Ici t, HasDerivAt (fun s => -(1 / c * Real.exp (-(c * (φ s - φ t)))))
      (φ₁ s * Real.exp (-(c * (φ s - φ t)))) s := by
    intro s hs
    have h := ((((h1.deriv1 s (h2.t0_pos.trans_le (ht.trans hs))).sub_const (φ t)).const_mul
      c).neg.exp.const_mul (1 / c)).neg
    convert! h using 1
    simp only [Pi.neg_apply]
    field_simp
  have hp : ∀ s ∈ Ioi t, 0 ≤ φ₁ s * Real.exp (-(c * (φ s - φ t))) := fun s hs =>
    mul_nonneg (h2.slope_pos s (ht.trans (le_of_lt hs))).le (Real.exp_pos _).le
  have hl : Tendsto (fun s => -(1 / c * Real.exp (-(c * (φ s - φ t))))) atTop (𝓝 0) := by
    have := ((tendsto_exp_neg_mul h2 hc (φ t)).const_mul (1 / c)).neg
    simpa using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp

/-- `∫ φ' (φ - g) e^(-(φ - g)) = 1`. -/
lemma integral_slope_mul_exp (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {t : ℝ}
    (ht : t₀ ≤ t) :
    IntegrableOn (fun s => φ₁ s * ((φ s - φ t) * Real.exp (-(φ s - φ t)))) (Ioi t) ∧
    ∫ s in Ioi t, φ₁ s * ((φ s - φ t) * Real.exp (-(φ s - φ t))) = 1 := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hd : ∀ s ∈ Ici t, HasDerivAt (fun s => -((1 + (φ s - φ t)) * Real.exp (-(φ s - φ t))))
      (φ₁ s * ((φ s - φ t) * Real.exp (-(φ s - φ t)))) s := by
    intro s hs
    have h0 := (h1.deriv1 s (h2.t0_pos.trans_le (ht.trans hs))).sub_const (φ t)
    have h := ((h0.const_add 1).mul h0.neg.exp).neg
    convert! h using 1
    simp; ring
  have hp : ∀ s ∈ Ioi t, 0 ≤ φ₁ s * ((φ s - φ t) * Real.exp (-(φ s - φ t))) := fun s hs => by
    have a := (h2.slope_pos s (ht.trans (le_of_lt hs))).le
    have b := sub_nonneg.2 (hm ht (ht.trans (le_of_lt hs)) (le_of_lt hs))
    positivity
  have hl : Tendsto (fun s => -((1 + (φ s - φ t)) * Real.exp (-(φ s - φ t)))) atTop (𝓝 0) := by
    have ha : Tendsto (fun s => φ s - φ t) atTop atTop :=
      tendsto_atTop_add_const_right _ _ h2.tendsto
    have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ha
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp ha
    have := (h4.add h3).neg
    simp only [add_zero, neg_zero] at this
    refine this.congr fun s => ?_
    simp only [Function.comp_apply]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp

/-- `e^(-φ)` relative to its value at `t`, written with the slope. -/
lemma rel_eq (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {t s : ℝ}
    (ht : t₀ ≤ t) (hts : t ≤ s) :
    φ₁ t * Real.exp (-(φ s - φ t))
      = φ₁ s * Real.exp (-(φ s - φ t) - (Real.log (φ₁ s) - Real.log (φ₁ t))) := by
  have a := h2.slope_pos t ht
  have b := h2.slope_pos s (ht.trans hts)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log a, Real.exp_log b]
  field_simp

/-- Pointwise first-order expansion of the relative frequency. -/
lemma rel_expansion (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) {t s : ℝ}
    (ht : t₀ ≤ t) (hts : t ≤ s) (hδ : δ (φ t) ≤ 1 / 16) :
    |φ₁ t * Real.exp (-(φ s - φ t))
        - φ₁ s * ((1 - K (φ t) * (φ s - φ t)) * Real.exp (-(φ s - φ t)))|
      ≤ 768 * δ (φ t) ^ 2 * (φ₁ s * Real.exp (-(7 / 8 * (φ s - φ t)))) := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  obtain ⟨e1, e2⟩ := h2.log_slope h1 ht hts
  have hd0 := h2.delta_pos (φ t) (hm self_mem_Ici ht ht)
  have hb := h2.slope_pos s (ht.trans hts)
  rw [rel_eq h1 h2 ht hts]
  set y := φ s - φ t with hy
  set E := Real.log (φ₁ s) - Real.log (φ₁ t) with hE
  set k := K (φ t)
  set d := δ (φ t)
  have hy0 : 0 ≤ y := sub_nonneg.2 (hm ht (ht.trans hts) hts)
  have hE1 : |E| ≤ y / 16 := e2.trans (by nlinarith)
  have h3 := abs_exp_sub_le (-E)
  rw [abs_neg, neg_sq] at h3
  have h4 : E ^ 2 ≤ d ^ 2 * y ^ 2 := by
    rw [← sq_abs, ← mul_pow]; gcongr
  have h5 : |Real.exp (-E) - (1 - k * y)| ≤ 3 / 2 * d ^ 2 * y ^ 2 * Real.exp (y / 16) := by
    have a : Real.exp (-E) - (1 - k * y) = (Real.exp (-E) - 1 - -E) - (E - k * y) := by ring
    rw [a]
    have h6 : 1 ≤ Real.exp (y / 16) := Real.one_le_exp (by positivity)
    have h7 : Real.exp |E| ≤ Real.exp (y / 16) := Real.exp_le_exp.2 hE1
    calc _ ≤ |Real.exp (-E) - 1 - -E| + |E - k * y| := abs_sub _ _
      _ ≤ d ^ 2 * y ^ 2 * Real.exp (y / 16) + d ^ 2 * y ^ 2 / 2 * Real.exp (y / 16) := by
          refine add_le_add (h3.trans (by gcongr)) (e1.trans ?_)
          exact le_mul_of_one_le_right (by positivity) h6
      _ = _ := by ring
  have h8 : 3 / 2 * d ^ 2 * y ^ 2 * Real.exp (y / 16) ≤ 768 * d ^ 2 * Real.exp (y / 8) := by
    have e : Real.exp (y / 8) = Real.exp (y / 16) * Real.exp (y / 16) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    calc _ ≤ 3 / 2 * d ^ 2 * (512 * Real.exp (y / 16)) * Real.exp (y / 16) := by
          gcongr; exact sq_le_exp hy0
      _ = _ := by ring
  have e3 : φ₁ s * Real.exp (-y - E) - φ₁ s * ((1 - k * y) * Real.exp (-y))
      = φ₁ s * Real.exp (-y) * (Real.exp (-E) - (1 - k * y)) := by
    rw [sub_eq_add_neg (-y) E, Real.exp_add]; ring
  have e4 : Real.exp (-(7 / 8 * y)) = Real.exp (-y) * Real.exp (y / 8) := by
    rw [← Real.exp_add]; ring_nf
  rw [e3, e4, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ φ₁ s * Real.exp (-y) * (768 * d ^ 2 * Real.exp (y / 8)) := by
        gcongr; exact h5.trans h8
    _ = _ := by ring

/-- `e^(-φ)` is integrable on the half-line. -/
lemma integrable_exp_neg (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D)
    (hδ : δ (φ t₀) ≤ 1 / 16) : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0) := by
  have hc : ContinuousOn (fun s => Real.exp (-φ s)) (Ici 0) := h1.cont.neg.rexp
  rw [← Ioc_union_Ioi_eq_Ioi h2.t0_pos.le]
  refine IntegrableOn.union ?_ ?_
  · exact ((hc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have h := (integral_slope_exp h1 h2 (c := 15 / 16) (by norm_num) le_rfl).1
    have hp := h2.slope_pos t₀ le_rfl
    refine (h.const_mul (Real.exp (-φ t₀) / φ₁ t₀)).mono' ?_ ?_
    · exact (hc.mono fun x hx => h2.t0_pos.le.trans (le_of_lt hx)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : t₀ ≤ s := le_of_lt hs
      have hm := (h2.strictMonoOn h1).monotoneOn self_mem_Ici hs' hs'
      have hb := h2.slope_pos s hs'
      have e2 := (abs_le.1 (h2.log_slope h1 le_rfl hs').2).1
      have hr := rel_eq h1 h2 le_rfl hs'
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have e : Real.exp (-φ s) = Real.exp (-φ t₀) / φ₁ t₀ *
          (φ₁ t₀ * Real.exp (-(φ s - φ t₀))) := by
        field_simp; rw [← Real.exp_add]; ring_nf
      rw [e, hr]
      gcongr
      nlinarith

/-- `q(t) = φ'(t) e^(φ(t)) ∫_t^∞ e^(-φ)`. -/
def qf (φ φ₁ : ℝ → ℝ) (t : ℝ) : ℝ := φ₁ t * Real.exp (φ t) * ∫ s in Ioi t, Real.exp (-φ s)

lemma qf_eq (t : ℝ) : qf φ φ₁ t = ∫ s in Ioi t, φ₁ t * Real.exp (-(φ s - φ t)) := by
  rw [qf, ← integral_const_mul]
  congr 1; ext s
  rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- The bounds `16/17 ≤ q ≤ 16/15` and the expansion `q = 1 - K + O(δ²)`. -/
lemma qf_bounds (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {t : ℝ} (ht : t₀ ≤ t) :
    16 / 17 ≤ qf φ φ₁ t ∧ qf φ φ₁ t ≤ 16 / 15 ∧
      |qf φ φ₁ t - (1 - K (φ t))| ≤ 900 * δ (φ t) ^ 2 := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hgt := hm self_mem_Ici ht ht
  have hδ : δ (φ t) ≤ 1 / 16 := (h2.delta_anti self_mem_Ici hgt hgt).trans hδ0
  have hd0 := h2.delta_pos (φ t) hgt
  have i0 : IntegrableOn (fun s => φ₁ t * Real.exp (-(φ s - φ t))) (Ioi t) := by
    have h := ((integrable_exp_neg h1 h2 hδ0).mono_set
      (Ioi_subset_Ioi (h2.t0_pos.le.trans ht))).const_mul (φ₁ t * Real.exp (φ t))
    refine h.congr (Eventually.of_forall fun s => ?_)
    simp only
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨ia, ea⟩ := integral_slope_exp h1 h2 (c := 17 / 16) (by norm_num) ht
  obtain ⟨ib, eb⟩ := integral_slope_exp h1 h2 (c := 15 / 16) (by norm_num) ht
  obtain ⟨ic, ec⟩ := integral_slope_exp h1 h2 (c := 7 / 8) (by norm_num) ht
  obtain ⟨i1, e1⟩ := integral_slope_exp h1 h2 (c := 1) one_pos ht
  obtain ⟨iy, ey⟩ := integral_slope_mul_exp h1 h2 ht
  have hb : ∀ s ∈ Ioi t, |Real.log (φ₁ s) - Real.log (φ₁ t)| ≤ (φ s - φ t) / 16 := by
    intro s hs
    have hs' : t ≤ s := le_of_lt hs
    have hy0 : 0 ≤ φ s - φ t := sub_nonneg.2 (hm ht (ht.trans hs') hs')
    exact (h2.log_slope h1 ht hs').2.trans (by nlinarith)
  rw [qf_eq]
  refine ⟨?_, ?_, ?_⟩
  · have h := setIntegral_mono_on ia i0 measurableSet_Ioi (fun s hs => by
      have hs' : t ≤ s := le_of_lt hs
      have := (abs_le.1 (hb s hs)).2
      have := h2.slope_pos s (ht.trans hs')
      rw [rel_eq h1 h2 ht hs']
      gcongr; linarith)
    rw [ea] at h; norm_num at h ⊢; exact h
  · have h := setIntegral_mono_on i0 ib measurableSet_Ioi (fun s hs => by
      have hs' : t ≤ s := le_of_lt hs
      have := (abs_le.1 (hb s hs)).1
      have := h2.slope_pos s (ht.trans hs')
      rw [rel_eq h1 h2 ht hs']
      gcongr; linarith)
    rw [eb] at h; norm_num at h ⊢; exact h
  · simp only [one_mul, div_one] at i1 e1
    have im : IntegrableOn (fun s => φ₁ s * ((1 - K (φ t) * (φ s - φ t))
        * Real.exp (-(φ s - φ t)))) (Ioi t) := by
      refine (i1.sub (iy.const_mul (K (φ t)))).congr (Eventually.of_forall fun s => ?_)
      simp only [Pi.sub_apply]; ring
    have em : ∫ s in Ioi t, φ₁ s * ((1 - K (φ t) * (φ s - φ t)) * Real.exp (-(φ s - φ t)))
        = 1 - K (φ t) := by
      have h := integral_sub i1 (iy.const_mul (K (φ t)))
      rw [integral_const_mul, e1, ey, mul_one] at h
      rw [← h]
      congr 1; ext s; ring
    have h := integral_sub i0 im
    rw [em] at h
    rw [← h]
    have hn := norm_integral_le_of_norm_le (ic.const_mul (768 * δ (φ t) ^ 2))
      (f := fun s => φ₁ t * Real.exp (-(φ s - φ t))
        - φ₁ s * ((1 - K (φ t) * (φ s - φ t)) * Real.exp (-(φ s - φ t)))) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact rel_expansion h1 h2 ht (le_of_lt hs) hδ)
    rw [integral_const_mul, ec, Real.norm_eq_abs] at hn
    refine hn.trans ?_
    have := sq_nonneg (δ (φ t))
    norm_num; linarith

end SofteningSpring
