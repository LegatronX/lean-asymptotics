module

public import SofteningSpring.HankelZero
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-! # Limits of `hankel` at zero: the constant of Euler -/

open Complex MeasureTheory Set Filter Topology
noncomputable section

namespace SofteningSpring

lemma one_add_I_ne : (1 + I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this

lemma one_add_I_mem : (1 + I : ℂ) ∈ slitPlane := Or.inl (by simp)

lemma norm_one_sub_I_le : ‖(1 - I : ℂ)‖ ≤ 2 := by
  have := norm_sub_le (1 : ℂ) I
  simp only [norm_one, Complex.norm_I] at this
  linarith

/-- Crude logarithmic bound for `ξ`. -/
lemma norm_log_xi_le {w x : ℝ} (hx : 0 < x) (hxw : x ≤ w) :
    ‖Complex.log (xi w)‖ ≤ 7 + 1 / x := by
  have hw : 0 < w := hx.trans_le hxw
  have h1 : 1 / 2 ≤ ‖xi w‖ := (xi_re hw).trans (Complex.re_le_norm _)
  have h2 : ‖xi w‖ ≤ 2 + 1 / x := by
    have a := norm_add_le qq (rt w / w)
    have b : ‖rt w / w‖ ≤ 1 / x + 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le]
      calc _ ≤ (1 + w) / w := by gcongr; exact norm_rt_le hw.le
        _ = 1 / w + 1 := by field_simp
        _ ≤ _ := by gcongr
    unfold xi
    linarith [norm_qq_le]
  have h0 : 0 < ‖xi w‖ := by linarith
  have h3 : |Real.log ‖xi w‖| ≤ ‖xi w‖ + 1 := by
    rw [abs_le]
    have a := Real.log_le_sub_one_of_pos h0
    have b := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
    rw [Real.log_inv] at b
    have c : ‖xi w‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h0 two_pos]; linarith
    constructor <;> linarith
  have h4 := Complex.norm_le_abs_re_add_abs_im (Complex.log (xi w))
  rw [Complex.log_re, Complex.log_im] at h4
  have h5 := Complex.abs_arg_le_pi (xi w)
  linarith [Real.pi_le_four]

lemma integrable_gauss (k : ℕ) : IntegrableOn (wt k 1) (Ioi 0) := integrable_wt k one_pos

/-- `∫₀^∞ 2 x e^(-x²) dx = 1`. -/
lemma integral_two_x_gauss : ∫ x in Ioi (0 : ℝ), 2 * x * wt 0 1 x = 1 := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ => Real.exp (-y)) (p := 2) two_pos
  rw [integral_exp_neg_Ioi_zero] at h
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_) h
  norm_num [wt]

/-- `∫₀^∞ 2 x e^(-x²) log x dx = -γ/2`. -/
lemma integral_two_x_gauss_log :
    ∫ x in Ioi (0 : ℝ), 2 * x * wt 0 1 x * Real.log x = -Real.eulerMascheroniConstant / 2 := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ => Real.log y * Real.exp (-y))
    (p := 2) two_pos
  rw [← Real.deriv_Gamma_one_eq_integral_log, Real.hasDerivAt_Gamma_one.deriv] at h
  have h2 : ∫ x in Ioi (0 : ℝ), 2 * (2 * x * wt 0 1 x * Real.log x)
      = -Real.eulerMascheroniConstant := by
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have : Real.log (x ^ (2 : ℝ)) = 2 * Real.log x := Real.log_rpow hx 2
    simp only [this, smul_eq_mul]
    norm_num [wt]; ring
  rw [integral_const_mul] at h2
  linarith

/-- The scaling factor `z^(-1/2)`. -/
def scl (z : ℝ) : ℝ := (Real.sqrt z)⁻¹

lemma scl_pos {z : ℝ} (hz : 0 < z) : 0 < scl z := inv_pos.2 (Real.sqrt_pos.2 hz)

lemma mul_scl_sq {z : ℝ} (hz : 0 < z) : z * scl z ^ 2 = 1 := by
  rw [scl, inv_pow, Real.sq_sqrt hz.le, mul_inv_cancel₀ hz.ne']

lemma log_scl {z : ℝ} (hz : 0 < z) : Real.log (scl z) = -Real.log z / 2 := by
  rw [scl, Real.log_inv, Real.log_sqrt hz.le]; ring

lemma tendsto_scl : Tendsto scl (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz using Real.sqrt_pos.2 hz

lemma one_le_scl {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) : 1 ≤ scl z :=
  (one_le_inv₀ (Real.sqrt_pos.2 hz)).2 (Real.sqrt_le_one.2 h1)

lemma lap_zero_scaled {z : ℝ} (hz : 0 < z) :
    lap 0 z = ∫ x in Ioi (0 : ℝ), ((2 * x * wt 0 1 x : ℝ) : ℂ) * primAmp (scl z * x) := by
  have hs := scl_pos hz
  have h := integral_comp_mul_left_Ioi
    (fun w : ℝ => ((2 * z * w * wt 0 z w : ℝ) : ℂ) * primAmp w) 0 hs
  rw [mul_zero, ← lap_zero_eq hz] at h
  have h2 : lap 0 z = scl z • ∫ x in Ioi (0 : ℝ),
      ((2 * z * (scl z * x) * wt 0 z (scl z * x) : ℝ) : ℂ) * primAmp (scl z * x) := by
    rw [h, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [h2, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have e := mul_scl_sq hz
  have e1 : wt 0 z (scl z * x) = wt 0 1 x := by
    unfold wt
    have : -z * (scl z * x) ^ 2 = -1 * x ^ 2 := by linear_combination (-x ^ 2) * e
    rw [this]; ring
  simp only [e1, Complex.real_smul]
  rw [← mul_assoc, ← ofReal_mul]
  congr 2
  linear_combination (2 * x * wt 0 1 x) * e

/-- The constant in the small-`z` expansion of the Laplace integral. -/
def lapConst : ℂ := (1 - I) * (-(Real.eulerMascheroniConstant : ℂ) / 2 + Complex.log (1 + I))

lemma gauss_bound {x : ℝ} (hx : 0 < x) :
    2 * x * wt 0 1 x * (2 * (x + 1 / x + (7 + 1 / x))) ≤ 36 * wt 0 1 x + 32 * wt 1 1 x := by
  have h0 := wt_nonneg 0 1 x
  rw [wt_succ]
  have e : 2 * x * wt 0 1 x * (2 * (x + 1 / x + (7 + 1 / x)))
      = (4 * x ^ 2 + 28 * x + 8) * wt 0 1 x := by field_simp; ring
  rw [e]
  nlinarith [mul_nonneg h0 (sq_nonneg (x - 1)), mul_nonneg h0 (sq_nonneg x)]

lemma tendsto_lap_zero :
    Tendsto (fun z : ℝ => lap 0 z + (1 - I) / 2 * Real.log z) (𝓝[>] 0) (𝓝 lapConst) := by
  have key : Tendsto (fun z : ℝ => ∫ x in Ioi (0 : ℝ), ((2 * x * wt 0 1 x : ℝ) : ℂ) *
      ((1 - I) * (Real.log x + Complex.log (xi (scl z * x))))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), ((2 * x * wt 0 1 x : ℝ) : ℂ) *
        ((1 - I) * (Real.log x + Complex.log (1 + I))))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 36 * wt 0 1 x + 32 * wt 1 1 x) ?_ ?_
      (((integrable_gauss 0).const_mul 36).add ((integrable_gauss 1).const_mul 32)) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hs := scl_pos hz
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hx' : 0 < scl z * x := mul_pos hs hx
      have hxne : ((scl z * x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx'.ne'
      have c1 : ContinuousAt (fun x : ℝ => ((2 * x * wt 0 1 x : ℝ) : ℂ)) x :=
        (continuous_ofReal.comp ((continuous_const.mul continuous_id).mul
          (continuous_wt 0 1))).continuousAt
      have c2 : ContinuousAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) x :=
        continuous_ofReal.continuousAt.comp (Real.continuousAt_log (ne_of_gt hx))
      have c3 : ContinuousAt xi (scl z * x) :=
        continuousAt_const.add ((hasDerivAt_rt _).continuousAt.div
          continuous_ofReal.continuousAt hxne)
      have c4 : ContinuousAt (fun x : ℝ => xi (scl z * x)) x :=
        ContinuousAt.comp (g := xi) (f := fun x : ℝ => scl z * x) c3 (by fun_prop)
      have c5 : ContinuousAt (fun x : ℝ => Complex.log (xi (scl z * x))) x :=
        c4.clog (Or.inl (by linarith [xi_re hx']))
      exact (c1.mul (continuousAt_const.mul (c2.add c5))).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
        with z hz hz1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have h0 := wt_nonneg 0 1 x
      have hle : x ≤ scl z * x := le_mul_of_one_le_left hx0.le (one_le_scl hz hz1)
      have a := norm_log_xi_le hx0 hle
      have b : ‖((Real.log x : ℝ) : ℂ)‖ ≤ x + 1 / x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have p := Real.log_le_sub_one_of_pos hx0
        have q := Real.log_le_sub_one_of_pos (inv_pos.2 hx0)
        rw [Real.log_inv] at q
        have : 0 < x⁻¹ := inv_pos.2 hx0
        rw [one_div]
        constructor <;> linarith
      refine le_trans ?_ (gauss_bound hx0)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul]
      gcongr
      · exact norm_one_sub_I_le
      · exact (norm_add_le _ _).trans (add_le_add b a)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 : Tendsto (fun z => scl z * x) (𝓝[>] 0) atTop := tendsto_scl.atTop_mul_const hx
      have h2 := (tendsto_xi.comp h1).clog one_add_I_mem
      exact ((h2.const_add _).const_mul _).const_mul _
  have ig : IntegrableOn (fun x : ℝ => 2 * x * wt 0 1 x) (Ioi 0) := by
    by_contra h
    have := integral_two_x_gauss
    rw [integral_undef h] at this
    norm_num at this
  have il : IntegrableOn (fun x : ℝ => 2 * x * wt 0 1 x * Real.log x) (Ioi 0) := by
    by_contra h
    have := integral_two_x_gauss_log
    rw [integral_undef h] at this
    have := Real.one_half_lt_eulerMascheroniConstant
    linarith
  have lim_eq : (∫ x in Ioi (0 : ℝ), ((2 * x * wt 0 1 x : ℝ) : ℂ) *
        ((1 - I) * (Real.log x + Complex.log (1 + I)))) = lapConst := by
    have e : ∀ x : ℝ, ((2 * x * wt 0 1 x : ℝ) : ℂ) * ((1 - I) * (Real.log x + Complex.log (1 + I)))
        = (1 - I) * ((2 * x * wt 0 1 x * Real.log x : ℝ) : ℂ)
          + (1 - I) * Complex.log (1 + I) * ((2 * x * wt 0 1 x : ℝ) : ℂ) := by
      intro x; push_cast; ring
    simp only [e]
    have i1 : Integrable (fun x : ℝ => (1 - I) * ((2 * x * wt 0 1 x * Real.log x : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := il.ofReal.const_mul _
    have i2 : Integrable (fun x : ℝ => (1 - I) * Complex.log (1 + I) *
      ((2 * x * wt 0 1 x : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := ig.ofReal.const_mul _
    have h := integral_add i1 i2
    rw [h, integral_const_mul, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, integral_two_x_gauss, integral_two_x_gauss_log]
    unfold lapConst; push_cast; ring
  rw [lim_eq] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : 0 < z := hz
  have hs := scl_pos hz0
  rw [lap_zero_scaled hz0]
  have e2 : ∀ x ∈ Ioi (0 : ℝ), ((2 * x * wt 0 1 x : ℝ) : ℂ) *
      ((1 - I) * (Real.log x + Complex.log (xi (scl z * x))))
      = ((2 * x * wt 0 1 x : ℝ) : ℂ) * primAmp (scl z * x)
        + (1 - I) / 2 * Real.log z * ((2 * x * wt 0 1 x : ℝ) : ℂ) := by
    intro x hx
    rw [primAmp_eq (mul_pos hs hx), Real.log_mul hs.ne' (ne_of_gt hx), log_scl hz0]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2]
  have i2 : Integrable (fun x : ℝ => (1 - I) / 2 * Real.log z *
      ((2 * x * wt 0 1 x : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := ig.ofReal.const_mul _
  have i1 : Integrable (fun x : ℝ => ((2 * x * wt 0 1 x : ℝ) : ℂ) * primAmp (scl z * x))
      (volume.restrict (Ioi 0)) := by
    refine (((integrable_gauss 1).const_mul (2 * scl z))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ((continuous_ofReal.comp ((continuous_const.mul continuous_id).mul
          (continuous_wt 0 1))).continuousOn).mul ?_
      exact continuousOn_primAmp.comp (by fun_prop) fun x hx => (mul_pos hs hx).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have h0 := wt_nonneg 0 1 x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), wt_succ]
      calc _ ≤ 2 * x * wt 0 1 x * (scl z * x) := by
            gcongr; exact norm_primAmp_le (mul_pos hs hx0).le
        _ = _ := by ring
  have h := integral_add i1 i2
  rw [h, integral_const_mul, integral_complex_ofReal, integral_two_x_gauss]
  simp

lemma half_le_norm_rt {w : ℝ} (hw : 0 < w) : w / 2 ≤ ‖rt w‖ := by
  have h := congrArg norm (rt_sq w)
  rw [norm_mul] at h
  have h2 : w ^ 2 / 2 ≤ ‖base w‖ := by
    rw [← base_im]; exact Complex.im_le_norm _
  nlinarith [norm_nonneg (rt w), sq_nonneg w]

lemma lap_one_scaled {z : ℝ} (hz : 0 < z) :
    z * lap 1 z = ∫ x in Ioi (0 : ℝ), ((wt 1 1 x : ℝ) : ℂ) * (scl z * amp (scl z * x)) := by
  have hs := scl_pos hz
  have h := integral_comp_mul_left_Ioi (fun w : ℝ => ((wt 1 z w : ℝ) : ℂ) * amp w) 0 hs
  rw [mul_zero] at h
  have h2 : (z : ℂ) * lap 1 z = ((z * scl z : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
      ((wt 1 z (scl z * x) : ℝ) : ℂ) * amp (scl z * x) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_assoc z, mul_inv_cancel₀ hs.ne',
      mul_one, lap]
  rw [h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have e := mul_scl_sq hz
  have e1 : wt 1 z (scl z * x) = scl z ^ 2 * wt 1 1 x := by
    unfold wt
    have : -z * (scl z * x) ^ 2 = -1 * x ^ 2 := by linear_combination (-x ^ 2) * e
    rw [this]; ring
  simp only [e1]
  have e' : (z : ℂ) * (scl z : ℂ) ^ 2 = 1 := by exact_mod_cast e
  push_cast
  linear_combination ((scl z : ℂ) * (wt 1 1 x : ℂ) * amp (scl z * x)) * e'

lemma scl_amp_eq {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    (b : ℂ) * amp (b * x) = 1 / x * (rt (b * x) / ((b * x : ℝ) : ℂ))⁻¹ := by
  have h := rt_mul_amp (b * x)
  have hr : rt (b * x) ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [eq_inv_of_mul_eq_one_right h]
  push_cast; field_simp

lemma qq_inv : qq⁻¹ = 1 - I := by
  refine inv_eq_of_mul_eq_one_right ?_
  unfold qq; linear_combination (-1 / 2 : ℂ) * I_sq

lemma qq_ne : qq ≠ 0 := fun h => by
  have := congrArg Complex.re h; rw [qq_re] at this; norm_num at this

lemma integrable_x_gauss : IntegrableOn (fun x : ℝ => 2 * x * wt 0 1 x) (Ioi 0) := by
  by_contra h
  have := integral_two_x_gauss
  rw [integral_undef h] at this
  norm_num at this

lemma tendsto_mul_lap_one :
    Tendsto (fun z : ℝ => (z : ℂ) * lap 1 z) (𝓝[>] 0) (𝓝 ((1 - I) / 2)) := by
  have key : Tendsto (fun z : ℝ => ∫ x in Ioi (0 : ℝ),
      ((wt 1 1 x : ℝ) : ℂ) * (scl z * amp (scl z * x))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), ((wt 1 1 x : ℝ) : ℂ) * (1 / x * qq⁻¹))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 2 * x * wt 0 1 x) ?_ ?_ integrable_x_gauss ?_
    · refine Eventually.of_forall fun z => Continuous.aestronglyMeasurable ?_
      exact (continuous_ofReal.comp (continuous_wt 1 1)).mul
        (continuous_const.mul (continuous_amp.comp (continuous_const.mul continuous_id)))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have hs := scl_pos hz
      have h0 := wt_nonneg 0 1 x
      have h1 := half_le_norm_rt (mul_pos hs hx0)
      have h2 := congrArg norm (rt_mul_amp (scl z * x))
      rw [norm_mul, norm_one] at h2
      have h3 : scl z * ‖amp (scl z * x)‖ ≤ 2 / x := by
        rw [le_div_iff₀ hx0]
        nlinarith [norm_nonneg (amp (scl z * x))]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (wt_nonneg _ _ _), Real.norm_of_nonneg hs.le, wt_succ]
      calc _ ≤ x ^ 2 * wt 0 1 x * (2 / x) := by gcongr
        _ = _ := by field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have h1 : Tendsto (fun z => scl z * x) (𝓝[>] 0) atTop := tendsto_scl.atTop_mul_const hx0
      have h2 := ((tendsto_rt_div.comp h1).inv₀ qq_ne).const_mul (1 / (x : ℂ))
      refine (h2.congr' ?_).const_mul _
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (scl_amp_eq (scl_pos hz) hx0).symm
  have lim_eq : (∫ x in Ioi (0 : ℝ), ((wt 1 1 x : ℝ) : ℂ) * (1 / x * qq⁻¹)) = (1 - I) / 2 := by
    have e : ∀ x ∈ Ioi (0 : ℝ), ((wt 1 1 x : ℝ) : ℂ) * (1 / x * qq⁻¹)
        = (1 - I) / 2 * ((2 * x * wt 0 1 x : ℝ) : ℂ) := by
      intro x hx
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
      rw [qq_inv, wt_succ]; push_cast; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_complex_ofReal,
      integral_two_x_gauss]
    simp
  rw [lim_eq] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using (lap_one_scaled hz).symm

lemma tendsto_mul_log : Tendsto (fun z : ℝ => z * Real.log z) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.continuous_mul_log.tendsto 0
  simp only [zero_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma tendsto_mul_lap_zero : Tendsto (fun z : ℝ => (z : ℂ) * lap 0 z) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := continuous_ofReal.tendsto (0 : ℝ)
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := hid.mul tendsto_lap_zero
  have h2 : Tendsto (fun z : ℝ => ((z * Real.log z : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp tendsto_mul_log
  have h3 := h1.sub (h2.const_mul ((1 - I) / 2))
  simp only [zero_mul, ofReal_zero, mul_zero, sub_zero] at h3
  refine h3.congr fun z => ?_
  push_cast; ring

lemma hc_eq : hc = 2 * (1 - I) / Real.pi := by
  have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : Complex.exp (-(Real.pi / 4 : ℝ) * I)
      = (Real.sqrt 2 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℂ) * I := by
    have : (-(Real.pi / 4 : ℝ) * I : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  rw [hc, e]; push_cast; field_simp
  linear_combination (1 - I) * h2

lemma log_one_add_I : Complex.log (1 + I) = Real.log 2 / 2 + Real.pi / 4 * I := by
  have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hexp : Complex.exp (((Real.log 2 / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * I) = 1 + I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      ← Real.log_sqrt (by norm_num), Real.exp_log (by positivity)]
    push_cast; linear_combination (1 + I) / 2 * h2
  have him : (((Real.log 2 / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * I).im = Real.pi / 4 := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  rw [← hexp, Complex.log_exp]
  · push_cast; ring
  · rw [him]; linarith [Real.pi_pos]
  · rw [him]; linarith [Real.pi_pos]

/-- Normalization at zero: real part tends to one, imaginary part has the logarithm of `Y₀`. -/
theorem tendsto_hankel_zero :
    Tendsto (fun z : ℝ => hankel z
      - 2 * I / Real.pi * (Real.log z - Real.log 2 + Real.eulerMascheroniConstant))
      (𝓝[>] 0) (𝓝 1) := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : Tendsto (fun z : ℝ => Complex.exp (z * I)) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_expI 0).continuousAt.tendsto
    simp only [ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun z : ℝ => (Complex.exp (z * I) - 1) * Real.log z) (𝓝[>] 0) (𝓝 0) := by
    have hb : ∀ z : ℝ, ‖(Complex.exp (z * I) - 1) * Real.log z‖ ≤ |z * Real.log z| := by
      intro z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      gcongr
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := z)
      rwa [mul_comm, Real.norm_eq_abs] at this
    have h0 := tendsto_mul_log.abs
    rw [abs_zero] at h0
    exact squeeze_zero_norm hb h0
  have h := ((he.mul tendsto_lap_zero).const_mul hc).add (hslope.const_mul (2 * I / Real.pi))
  have hlim : hc * (1 * lapConst) + 2 * I / Real.pi * 0
      = 1 - 2 * I / Real.pi * (Real.log 2 - Real.eulerMascheroniConstant) := by
    rw [hc_eq, lapConst, log_one_add_I]
    field_simp
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  rw [hlim] at h
  have h' := h.add_const (2 * I / Real.pi * (Real.log 2 - Real.eulerMascheroniConstant))
  rw [sub_add_cancel] at h'
  refine h'.congr fun z => ?_
  unfold hankel
  rw [hc_eq]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- `z H'(z) → 2 i / π`. -/
theorem tendsto_mul_hankel'_zero :
    Tendsto (fun z : ℝ => (z : ℂ) * hankel' z) (𝓝[>] 0) (𝓝 (2 * I / Real.pi)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : Tendsto (fun z : ℝ => Complex.exp (z * I)) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_expI 0).continuousAt.tendsto
    simp only [ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := (he.mul ((tendsto_mul_lap_zero.const_mul I).sub tendsto_mul_lap_one)).const_mul hc
  have hlim : hc * (1 * (I * 0 - (1 - I) / 2)) = 2 * I / Real.pi := by
    rw [hc_eq]; field_simp; linear_combination (-1 : ℂ) * I_sq
  rw [hlim] at h
  refine h.congr fun z => ?_
  unfold hankel'; ring

end SofteningSpring
