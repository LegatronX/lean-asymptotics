module

public import SofteningSpring.Hankel
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # Behaviour of the Laplace integrals near zero -/

open Complex MeasureTheory Set Filter Topology
noncomputable section

namespace SofteningSpring

/-- The square root of `base w`. -/
def rt (w : ℝ) : ℂ := base w ^ (1 / 2 : ℂ)

lemma rt_sq (w : ℝ) : rt w * rt w = base w := by
  rw [rt, ← Complex.cpow_add _ _ (base_ne w)]; norm_num

lemma rt_mul_amp (w : ℝ) : rt w * amp w = 1 := by
  rw [rt, amp, ← Complex.cpow_add _ _ (base_ne w)]; norm_num

lemma rt_zero : rt 0 = 1 := by simp [rt, base]

lemma rt_re_nonneg (w : ℝ) : 0 ≤ (rt w).re := by
  rw [rt, Complex.cpow_def_of_ne_zero (base_ne w), Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have e : (Complex.log (base w) * (1 / 2)).im = (base w).arg / 2 := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
  rw [e]
  constructor
  · linarith [Complex.neg_pi_lt_arg (base w)]
  · linarith [Complex.arg_le_pi (base w)]

lemma one_le_rt_re (w : ℝ) : 1 ≤ (rt w).re := by
  have h := congrArg Complex.re (rt_sq w)
  rw [Complex.mul_re, base_re] at h
  nlinarith [rt_re_nonneg w, mul_self_nonneg (rt w).im]

lemma hasDerivAt_rt (w : ℝ) : HasDerivAt rt (I * w / 2 * amp w) w := by
  have h0 : HasDerivAt (fun x : ℂ => x ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * base w ^ ((1 / 2 : ℂ) - 1) * 1) (base w) :=
    (hasDerivAt_id (base w)).cpow_const (base_mem w)
  have h := h0.comp w (hasDerivAt_base w)
  convert! h using 1
  have : (1 / 2 : ℂ) - 1 = -(1 / 2) := by norm_num
  rw [this, amp]; ring

/-- `(1 + i) / 2`, the square root of `i / 2`. -/
def qq : ℂ := (1 + I) / 2

lemma qq_re : qq.re = 1 / 2 := by simp [qq]

lemma norm_qq_le : ‖qq‖ ≤ 1 := by
  rw [qq, norm_div]
  have := norm_add_le (1 : ℂ) I
  simp only [norm_one, Complex.norm_I, Complex.norm_ofNat] at *
  linarith

/-- Explicit primitive of `amp` on `[0, ∞)`. -/
def primAmp (w : ℝ) : ℂ := (1 - I) * Complex.log (qq * w + rt w)

lemma primAmp_arg_re {w : ℝ} (hw : 0 ≤ w) : 1 ≤ (qq * w + rt w).re := by
  rw [Complex.add_re, Complex.re_mul_ofReal, qq_re]
  linarith [one_le_rt_re w]

lemma hasDerivAt_primAmp {w : ℝ} (hw : 0 ≤ w) : HasDerivAt primAmp (amp w) w := by
  have hre := primAmp_arg_re hw
  have hs : qq * w + rt w ∈ slitPlane := Or.inl (by linarith)
  have h1 : HasDerivAt (fun w : ℝ => qq * (w : ℂ) + rt w) (qq + I * w / 2 * amp w) w := by
    have := ((hasDerivAt_id w).ofReal_comp.const_mul qq).add (hasDerivAt_rt w)
    convert! this using 1
    simp
  have h := (h1.clog_real hs).const_mul (1 - I)
  convert! h using 1
  have hne := slitPlane_ne_zero hs
  rw [← mul_div_assoc, eq_div_iff hne]
  have h2 := rt_mul_amp w
  unfold qq
  linear_combination h2 + ((1 : ℂ) / 2 + w * amp w / 2) * I_sq

lemma primAmp_zero : primAmp 0 = 0 := by simp [primAmp, rt_zero]

lemma norm_primAmp_le {w : ℝ} (hw : 0 ≤ w) : ‖primAmp w‖ ≤ w := by
  have h := (convex_Icc (0 : ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (f := primAmp) (f' := amp)
    (fun x (hx : x ∈ Icc 0 w) => (hasDerivAt_primAmp hx.1).hasDerivWithinAt)
    (fun x _ => norm_amp_le_one x) (left_mem_Icc.2 hw) (right_mem_Icc.2 hw)
  rw [primAmp_zero, sub_zero, sub_zero, Real.norm_of_nonneg hw] at h
  linarith

lemma continuousOn_primAmp : ContinuousOn primAmp (Ici 0) :=
  fun w hw => (hasDerivAt_primAmp hw).continuousAt.continuousWithinAt

/-- Integration by parts. -/
lemma lap_zero_eq {z : ℝ} (hz : 0 < z) :
    lap 0 z = ∫ w in Ioi (0 : ℝ), ((2 * z * w * wt 0 z w : ℝ) : ℂ) * primAmp w := by
  have hd : ∀ w ∈ Ici (0 : ℝ),
      HasDerivAt (fun w => ((wt 0 z w : ℝ) : ℂ) * primAmp w)
        (((wt 0 z w : ℝ) : ℂ) * amp w - ((2 * z * w * wt 0 z w : ℝ) : ℂ) * primAmp w) w := by
    intro w hw
    have h := (hasDerivAt_wt_w z w).ofReal_comp.mul (hasDerivAt_primAmp hw)
    convert! h using 1
    push_cast; ring
  have hc : ContinuousOn primAmp (Ioi 0) := continuousOn_primAmp.mono Ioi_subset_Ici_self
  have hw0 := continuous_wt 0 z
  have i0 := integrable_wt_mul_amp 0 hz
  have i1 : IntegrableOn (fun w : ℝ => ((2 * z * w * wt 0 z w : ℝ) : ℂ) * primAmp w) (Ioi 0) := by
    refine ((integrable_wt 1 hz).const_mul (2 * z)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Continuous.continuousOn (by fun_prop)).mul hc
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw' : (0 : ℝ) ≤ w := le_of_lt hw
      have h0 := wt_nonneg 0 z w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), wt_succ]
      calc _ ≤ 2 * z * w * wt 0 z w * w := by gcongr; exact norm_primAmp_le hw'
        _ = _ := by ring
  have i2 : IntegrableOn (fun w : ℝ => ((wt 0 z w : ℝ) : ℂ) * primAmp w) (Ioi 0) := by
    refine ((integrable_wt 0 hz).add (integrable_wt 1 hz)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Continuous.continuousOn (by fun_prop)).mul hc
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw' : (0 : ℝ) ≤ w := le_of_lt hw
      have h0 := wt_nonneg 0 z w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Pi.add_apply, wt_succ]
      calc _ ≤ wt 0 z w * w := by gcongr; exact norm_primAmp_le hw'
        _ ≤ _ := by nlinarith [sq_nonneg (w - 1), mul_nonneg h0 (sq_nonneg (w - 1)), mul_nonneg h0 hw']
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun w hw => hd w (le_of_lt hw)) (i0.sub i1) i2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) hd (i0.sub i1) hlim
  have h3 := integral_sub i0 i1
  rw [h3, primAmp_zero, mul_zero, sub_zero] at h
  exact sub_eq_zero.1 h

/-- The bounded factor `ξ(w) = (1 + i)/2 + √(1 + i w²/2) / w`. -/
def xi (w : ℝ) : ℂ := qq + rt w / w

lemma xi_re {w : ℝ} (hw : 0 < w) : 1 / 2 ≤ (xi w).re := by
  rw [xi, Complex.add_re, qq_re, Complex.div_ofReal_re]
  have := rt_re_nonneg w
  have : 0 ≤ (rt w).re / w := by positivity
  linarith

lemma primAmp_eq {w : ℝ} (hw : 0 < w) :
    primAmp w = (1 - I) * (Real.log w + Complex.log (xi w)) := by
  have hne : xi w ≠ 0 := fun h => by
    have := xi_re hw; rw [h] at this; norm_num at this
  rw [← Complex.log_ofReal_mul hw hne, primAmp]
  congr 2
  have : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  unfold xi; field_simp

lemma norm_rt_div_sub_le {w : ℝ} (hw : 0 < w) : ‖rt w / w - qq‖ ≤ 2 / w ^ 2 := by
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have h1 : (rt w / w - qq) * xi w = 1 / (w : ℂ) ^ 2 := by
    have h := rt_sq w
    unfold xi qq
    unfold base at h
    field_simp
    linear_combination 4 * h - (w : ℂ) ^ 2 * I_sq
  have h2 : 1 / 2 ≤ ‖xi w‖ := (xi_re hw).trans (Complex.re_le_norm _)
  have h3 := congrArg norm h1
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw.le] at h3
  have h4 : ‖rt w / w - qq‖ * (1 / 2) ≤ 1 / w ^ 2 := by
    rw [← h3]; gcongr
  calc _ = 2 * (‖rt w / w - qq‖ * (1 / 2)) := by ring
    _ ≤ 2 * (1 / w ^ 2) := by gcongr
    _ = _ := by ring

lemma norm_rt_le {w : ℝ} (hw : 0 ≤ w) : ‖rt w‖ ≤ 1 + w := by
  have h := congrArg norm (rt_sq w)
  rw [norm_mul] at h
  have h2 := norm_base_le w
  nlinarith [norm_nonneg (rt w), sq_nonneg w]

lemma tendsto_rt_div : Tendsto (fun w : ℝ => rt w / w) atTop (𝓝 qq) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun w : ℝ => 2 / w ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with w hw using norm_rt_div_sub_le hw

lemma tendsto_xi : Tendsto xi atTop (𝓝 (1 + I)) := by
  have h := tendsto_rt_div.const_add qq
  have e : qq + qq = 1 + I := by unfold qq; ring
  rw [e] at h
  exact h

end SofteningSpring
