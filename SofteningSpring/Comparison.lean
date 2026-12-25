module

public import SofteningSpring.Tail
public import SofteningSpring.Bessel

@[expose] public section

/-! # The time `T` and the comparison functions -/

open Set Filter Topology MeasureTheory
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

/-- Growth of `φ' e^φ` along the half-line. -/
lemma slope_exp_growth (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D)
    (hδ0 : δ (φ t₀) ≤ 1 / 16) {t s : ℝ} (ht : t₀ ≤ t) (hts : t ≤ s) :
    φ₁ t * Real.exp (φ t) * Real.exp (15 / 16 * (φ s - φ t)) ≤ φ₁ s * Real.exp (φ s) := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hgt := hm self_mem_Ici ht ht
  have hy : 0 ≤ φ s - φ t := sub_nonneg.2 (hm ht (ht.trans hts) hts)
  have hδ : δ (φ t) ≤ 1 / 16 := (h2.delta_anti self_mem_Ici hgt hgt).trans hδ0
  have a := h2.slope_pos t ht
  have b := h2.slope_pos s (ht.trans hts)
  have e := (abs_le.1 (h2.log_slope h1 ht hts).2).1
  have : φ₁ t = Real.exp (Real.log (φ₁ t)) := (Real.exp_log a).symm
  have h' : φ₁ s = Real.exp (Real.log (φ₁ s)) := (Real.exp_log b).symm
  rw [this, h', ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

/-- Existence of the time `T`, the largest root of `φ'(T) = λ e^(-φ(T))`. -/
lemma exists_T (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {L : ℝ} (hL : φ₁ t₀ * Real.exp (φ t₀) ≤ L) :
    ∃ T ≥ t₀, L = φ₁ T * Real.exp (φ T) ∧ ∀ t > T, φ₁ t * Real.exp (φ t) ≠ L := by
  have hc : ContinuousOn (fun t => φ₁ t * Real.exp (φ t)) (Ici t₀) := fun t ht =>
    (((h1.deriv2 t (h2.t0_pos.trans_le ht)).continuousAt).mul
      ((h1.deriv1 t (h2.t0_pos.trans_le ht)).continuousAt.rexp)).continuousWithinAt
  have hp := h2.slope_pos t₀ le_rfl
  have hlim : Tendsto (fun t => φ₁ t * Real.exp (φ t)) atTop atTop := by
    have h3 : Tendsto (fun t => φ₁ t₀ * Real.exp (φ t₀) * Real.exp (15 / 16 * (φ t - φ t₀)))
        atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp ?_)
      exact (tendsto_atTop_add_const_right _ (-φ t₀) h2.tendsto).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' _ ?_ h3
    filter_upwards [eventually_ge_atTop t₀] with t ht using slope_exp_growth h1 h2 hδ0 le_rfl ht
  obtain ⟨T1, hT1, hT1'⟩ := ((eventually_ge_atTop t₀).and
    (hlim.eventually (eventually_ge_atTop L))).exists
  obtain ⟨T, hT, hTe⟩ := intermediate_value_Icc hT1 (hc.mono Icc_subset_Ici_self) ⟨hL, hT1'⟩
  refine ⟨T, hT.1, hTe.symm, fun t ht he => ?_⟩
  have g := slope_exp_growth h1 h2 hδ0 hT.1 ht.le
  have hφ := h2.strictMonoOn h1 hT.1 (hT.1.trans ht.le) ht
  have e1 : 1 < Real.exp (15 / 16 * (φ t - φ T)) := Real.one_lt_exp_iff.2 (by linarith)
  have hpT := h2.slope_pos T hT.1
  have h5 : 0 < φ₁ T * Real.exp (φ T) := by positivity
  simp only at hTe
  rw [he, hTe] at g
  rw [hTe] at h5
  nlinarith

/-- Negative powers of `λ` are negligible with respect to `δ(u)²`. -/
lemma exists_small (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hg0 : 1 ≤ φ t₀)
    (hδ0 : δ (φ t₀) ≤ 1 / 16) {s : ℝ} (hs : 0 < s) :
    ∃ C, 0 < C ∧ ∀ T ≥ t₀, (φ₁ T * Real.exp (φ T)) ^ (-s) ≤ C * δ (φ T) ^ 2 := by
  obtain ⟨C, hC, hCb⟩ := h2.delta_exp hg0 (c := s * (15 / 32)) (by positivity)
  have hp := h2.slope_pos t₀ le_rfl
  have hd := h2.delta_pos _ (le_refl (φ t₀))
  set P := φ₁ t₀ * Real.exp (φ t₀) with hP
  have hP0 : 0 < P := by positivity
  refine ⟨P ^ (-s) * (C / δ (φ t₀)) ^ 2, by positivity, fun T hT => ?_⟩
  have hm := (h2.strictMonoOn h1).monotoneOn self_mem_Ici hT hT
  have g := slope_exp_growth h1 h2 hδ0 le_rfl hT
  have b := hCb (φ t₀) (φ T) le_rfl hm
  set y := φ T - φ t₀
  have hdT := h2.delta_pos _ hm
  have h3 : (φ₁ T * Real.exp (φ T)) ^ (-s) ≤ (P * Real.exp (15 / 16 * y)) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) g (by linarith)
  have h4 : (P * Real.exp (15 / 16 * y)) ^ (-s)
      = P ^ (-s) * (Real.exp (-(s * (15 / 32) * y))) ^ 2 := by
    rw [Real.mul_rpow hP0.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  have h5 : Real.exp (-(s * (15 / 32) * y)) ≤ C / δ (φ t₀) * δ (φ T) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd, one_mul]
    linarith
  calc _ ≤ P ^ (-s) * (Real.exp (-(s * (15 / 32) * y))) ^ 2 := h3.trans_eq h4
    _ ≤ P ^ (-s) * (C / δ (φ t₀) * δ (φ T)) ^ 2 := by gcongr
    _ = _ := by ring

/-- The tail `∫_t^∞ e^(-φ)`. -/
def tail (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi t, Real.exp (-φ s)

variable (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0))

include hi in
lemma tail_eq {t : ℝ} (ht : 0 ≤ t) :
    tail φ t = tail φ 0 - ∫ s in (0 : ℝ)..t, Real.exp (-φ s) := by
  have h := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))
  unfold tail; linarith

include hi in
lemma hasDerivAt_tail (h1 : H1 φ φ₁ φ₂ σ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tail φ) (-Real.exp (-φ t)) t := by
  have hc : ContinuousOn (fun s => Real.exp (-φ s)) (Ici 0) := h1.cont.neg.rexp
  have hct : ContinuousAt (fun s => Real.exp (-φ s)) t := hc.continuousAt (Ici_mem_nhds ht)
  have hii : IntervalIntegrable (fun s => Real.exp (-φ s)) volume 0 t :=
    (hc.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter (fun s => Real.exp (-φ s)) (𝓝 t) volume :=
    (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have h := (intervalIntegral.integral_hasDerivAt_right hii hsm hct).const_sub (tail φ 0)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using tail_eq hi (le_of_lt hs)

include hi in
lemma tail_pos {t : ℝ} (ht : 0 ≤ t) : 0 < tail φ t := by
  have h := hi.mono_set (Ioi_subset_Ioi ht)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun s => (Real.exp_pos _).le) h).2 ?_
  have : Function.support (fun s => Real.exp (-φ s)) = univ := by
    ext s; simp [Real.exp_ne_zero]
  rw [this, univ_inter]; simp

/-- `m = e^(-φ) / ∫_t^∞ e^(-φ)`. -/
def mm (φ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-φ t) / tail φ t

include hi in
lemma mm_pos {t : ℝ} (ht : 0 ≤ t) : 0 < mm φ t := div_pos (Real.exp_pos _) (tail_pos hi ht)

include hi in
lemma hasDerivAt_mm (h1 : H1 φ φ₁ φ₂ σ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mm φ) (mm φ t * (mm φ t - φ₁ t)) t := by
  have hp := (tail_pos hi ht.le).ne'
  have h := ((h1.deriv1 t ht).neg.exp).div (hasDerivAt_tail hi h1 ht) hp
  convert! h using 1
  unfold mm
  simp only [Pi.neg_apply]
  field_simp; ring

/-- The potential error `χ` of the comparison functions. -/
def chi (φ φ₁ φ₂ : ℝ → ℝ) (t : ℝ) : ℝ := φ₂ t / 2 + φ₁ t ^ 2 / 4 - mm φ t ^ 2 / 4

/-- `m^(-1/2)`. -/
def hh (φ : ℝ → ℝ) (t : ℝ) : ℝ := (mm φ t) ^ (-(1 / 2) : ℝ)

include hi in
lemma hh_pos {t : ℝ} (ht : 0 ≤ t) : 0 < hh φ t := Real.rpow_pos_of_pos (mm_pos hi ht) _

include hi in
lemma hh_sq {t : ℝ} (ht : 0 ≤ t) : hh φ t ^ 2 = 1 / mm φ t := by
  rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul (mm_pos hi ht).le]
  norm_num [Real.rpow_neg_one]

include hi in
lemma hasDerivAt_hh (h1 : H1 φ φ₁ φ₂ σ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hh φ) (-(mm φ t - φ₁ t) / 2 * hh φ t) t := by
  have hp := mm_pos hi ht.le
  have h := (hasDerivAt_mm hi h1 ht).rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl hp.ne')
  convert! h using 1
  rw [Real.rpow_sub_one hp.ne', hh]
  field_simp

/-- A comparison function `m^(-1/2) w(ζ)`, `ζ = λ ∫_t^∞ e^(-φ)`, for a function `w` on `(0,∞)`. -/
def cmp (φ : ℝ → ℝ) (w : ℝ → ℝ) (L t : ℝ) : ℝ := hh φ t * w (L * tail φ t)

/-- Its derivative; `w'` is the derivative of `w`. -/
def cmp' (φ φ₁ : ℝ → ℝ) (w w' : ℝ → ℝ) (L t : ℝ) : ℝ :=
  -(mm φ t - φ₁ t) / 2 * cmp φ w L t - L * Real.exp (-φ t) * cmp φ w' L t

include hi in
lemma hasDerivAt_cmp (h1 : H1 φ φ₁ φ₂ σ) {w w' : ℝ → ℝ}
    (hw : ∀ z > 0, HasDerivAt w (w' z) z) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (cmp φ w L) (cmp' φ φ₁ w w' L t) t := by
  have hz := mul_pos hL (tail_pos hi ht.le)
  have h3 := (hw _ hz).comp t ((hasDerivAt_tail hi h1 ht).const_mul L)
  have h := (hasDerivAt_hh hi h1 ht).mul h3
  convert! h using 1
  unfold cmp' cmp
  simp only [Function.comp_apply]; ring

include hi in
/-- The comparison functions solve `U'' = (χ - ω²) U`. -/
lemma hasDerivAt_cmp' (h1 : H1 φ φ₁ φ₂ σ) {w w' : ℝ → ℝ}
    (hw : ∀ z > 0, HasDerivAt w (w' z) z)
    (hw' : ∀ z > 0, HasDerivAt w' (-(w' z / z) - w z) z) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    HasDerivAt (cmp' φ φ₁ w w' L)
      ((chi φ φ₁ φ₂ t - (L * Real.exp (-φ t)) ^ 2) * cmp φ w L t) t := by
  have hz := mul_pos hL (tail_pos hi ht.le)
  have hU := hasDerivAt_cmp hi h1 hw hL ht
  have h3 := (hw' _ hz).comp t ((hasDerivAt_tail hi h1 ht).const_mul L)
  have hU' := (hasDerivAt_hh hi h1 ht).mul h3
  have hom := ((h1.deriv1 t ht).neg.exp).const_mul L
  have hm := (((hasDerivAt_mm hi h1 ht).sub (h1.deriv2 t ht)).neg).div_const 2
  have h := (hm.mul hU).sub (hom.mul hU')
  convert! h using 1
  have ht0 := (tail_pos hi ht.le).ne'
  have em : mm φ t * tail φ t = Real.exp (-φ t) := by
    unfold mm; field_simp
  have hL0 := hL.ne'
  unfold chi cmp' cmp
  simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  rw [← em]
  field_simp
  ring

include hi in
/-- Wronskian of the two comparison functions. -/
lemma cmp_wronskian {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    cmp φ bJ L t * cmp' φ φ₁ bY dY L t - cmp' φ φ₁ bJ dJ L t * cmp φ bY L t
      = -(2 / Real.pi) := by
  have hz := mul_pos hL (tail_pos hi ht)
  have h := bessel_wronskian hz
  have hs := hh_sq hi ht
  have hm := (mm_pos hi ht).ne'
  have ht0 := (tail_pos hi ht).ne'
  have em : mm φ t * tail φ t = Real.exp (-φ t) := by unfold mm; field_simp
  have e1 : hh φ t ^ 2 * (L * Real.exp (-φ t)) = L * tail φ t := by
    rw [hs, ← em]; field_simp
  rw [← h]
  unfold cmp' cmp
  linear_combination (-(bJ (L * tail φ t) * dY (L * tail φ t)
    - bY (L * tail φ t) * dJ (L * tail φ t))) * e1

end SofteningSpring
