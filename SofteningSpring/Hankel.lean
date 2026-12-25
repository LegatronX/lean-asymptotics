module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # One Laplace integral for the pair `J₀ + i Y₀` -/

open Complex MeasureTheory Set Filter Topology
noncomputable section

namespace SofteningSpring

/-- `1 + i w² / 2`, a number with real part one. -/
def base (w : ℝ) : ℂ := 1 + I * (w : ℂ) ^ 2 / 2

/-- The amplitude `(1 + i w² / 2)^(-1/2)`. -/
def amp (w : ℝ) : ℂ := base w ^ (-(1 / 2) : ℂ)

lemma base_re (w : ℝ) : (base w).re = 1 := by
  simp [base, ← ofReal_pow]

lemma base_im (w : ℝ) : (base w).im = w ^ 2 / 2 := by
  simp [base, ← ofReal_pow]

lemma base_mem (w : ℝ) : base w ∈ slitPlane := Or.inl (by simp [base_re])

lemma base_ne (w : ℝ) : base w ≠ 0 := slitPlane_ne_zero (base_mem w)

lemma one_le_norm_base (w : ℝ) : 1 ≤ ‖base w‖ := by
  simpa [base_re] using Complex.re_le_norm (base w)

lemma hasDerivAt_base (w : ℝ) : HasDerivAt base (I * w) w := by
  have h := (((hasDerivAt_id w).ofReal_comp.pow 2).const_mul I).div_const 2 |>.const_add 1
  convert! h using 1
  simp; ring

lemma hasDerivAt_amp (w : ℝ) :
    HasDerivAt amp (-(I * w / 2) * amp w / base w) w := by
  have h0 : HasDerivAt (fun x : ℂ => x ^ (-(1 / 2) : ℂ))
      ((-(1 / 2) : ℂ) * base w ^ ((-(1 / 2) : ℂ) - 1) * 1) (base w) :=
    (hasDerivAt_id (base w)).cpow_const (base_mem w)
  have h := h0.comp w (hasDerivAt_base w)
  convert! h using 1
  rw [Complex.cpow_sub _ _ (base_ne w), Complex.cpow_one, amp]
  ring

lemma continuous_amp : Continuous amp :=
  continuous_iff_continuousAt.2 fun w => (hasDerivAt_amp w).continuousAt

lemma norm_amp (w : ℝ) : ‖amp w‖ = ‖base w‖ ^ (-(1 / 2) : ℝ) := by
  rw [amp, Complex.norm_cpow_of_ne_zero (base_ne w)]
  norm_num

lemma norm_amp_le_one (w : ℝ) : ‖amp w‖ ≤ 1 := by
  rw [norm_amp]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm_base w) (by norm_num)

/-- The real weight `w^(2k) e^(-z w²)`. -/
def wt (k : ℕ) (z w : ℝ) : ℝ := w ^ (2 * k) * Real.exp (-z * w ^ 2)

lemma wt_nonneg (k : ℕ) (z w : ℝ) : 0 ≤ wt k z w := by
  unfold wt; rw [pow_mul]; positivity

lemma continuous_wt (k : ℕ) (z : ℝ) : Continuous (wt k z) := by
  unfold wt; fun_prop

lemma integrable_wt (k : ℕ) {z : ℝ} (hz : 0 < z) : IntegrableOn (wt k z) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hz (s := ((2 * k : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)).integrableOn (s := Ioi (0 : ℝ))
  simp only [Real.rpow_natCast] at h
  exact h

lemma norm_wt_mul_amp_le (k : ℕ) (z w : ℝ) : ‖((wt k z w : ℝ) : ℂ) * amp w‖ ≤ wt k z w := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg k z w)]
  exact mul_le_of_le_one_right (wt_nonneg k z w) (norm_amp_le_one w)

lemma continuous_wt_mul_amp (k : ℕ) (z : ℝ) :
    Continuous fun w : ℝ => ((wt k z w : ℝ) : ℂ) * amp w :=
  (continuous_ofReal.comp (continuous_wt k z)).mul continuous_amp

lemma integrable_wt_mul_amp (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun w : ℝ => ((wt k z w : ℝ) : ℂ) * amp w) (Ioi 0) :=
  (integrable_wt k hz).mono' (continuous_wt_mul_amp k z).aestronglyMeasurable
    (Eventually.of_forall fun w => norm_wt_mul_amp_le k z w)

/-- `∫₀^∞ w^(2k) e^(-z w²) (1 + i w²/2)^(-1/2) dw`. -/
def lap (k : ℕ) (z : ℝ) : ℂ := ∫ w in Ioi (0 : ℝ), ((wt k z w : ℝ) : ℂ) * amp w

lemma wt_anti (k : ℕ) {y z : ℝ} (h : y ≤ z) (w : ℝ) : wt k z w ≤ wt k y w := by
  unfold wt
  have h0 : (0 : ℝ) ≤ w ^ (2 * k) := by rw [pow_mul]; positivity
  gcongr

lemma hasDerivAt_wt (k : ℕ) (z w : ℝ) :
    HasDerivAt (fun y => wt k y w) (-wt (k + 1) z w) z := by
  have h := (((hasDerivAt_id z).neg.mul_const (w ^ 2)).exp).const_mul (w ^ (2 * k))
  unfold wt
  convert! h using 1
  simp; ring

/-- Differentiation under the integral sign. -/
lemma hasDerivAt_lap (k : ℕ) {z : ℝ} (hz : 0 < z) : HasDerivAt (lap k) (-lap (k + 1) z) z := by
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℝ)
    (F := fun y w => ((wt k y w : ℝ) : ℂ) * amp w)
    (F' := fun y w => ((-wt (k + 1) y w : ℝ) : ℂ) * amp w)
    (bound := fun w => wt (k + 1) (z / 2) w) (x₀ := z) (s := Ioi (z / 2))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => (continuous_wt_mul_amp k y).aestronglyMeasurable)
    (integrable_wt_mul_amp k hz)
    (((continuous_ofReal.comp (continuous_wt (k + 1) z).neg).mul
      continuous_amp).aestronglyMeasurable)
    (Eventually.of_forall fun w y hy => by
      rw [ofReal_neg, neg_mul, norm_neg]
      exact (norm_wt_mul_amp_le (k + 1) y w).trans (wt_anti _ (le_of_lt hy) w))
    (integrable_wt (k + 1) (by linarith))
    (Eventually.of_forall fun w y _ => ((hasDerivAt_wt k y w).ofReal_comp).mul_const (amp w))).2
  convert! key using 1
  simp only [ofReal_neg, neg_mul, lap]
  exact (integral_neg _).symm

lemma hasDerivAt_wt_w (z w : ℝ) :
    HasDerivAt (fun w => wt 0 z w) (-(2 * z * w) * wt 0 z w) w := by
  have h := (((hasDerivAt_id w).pow 2).const_mul (-z)).exp
  unfold wt
  simp only [mul_zero, pow_zero, one_mul]
  convert! h using 1
  simp; ring

/-- The primitive used for the differential equation. -/
def prim (z w : ℝ) : ℂ := I * w * base w * (((wt 0 z w : ℝ) : ℂ) * amp w)

lemma hasDerivAt_prim (z w : ℝ) :
    HasDerivAt (prim z) (z * (((wt 2 z w : ℝ) : ℂ) * amp w)
      - (2 * I * z + 1) * (((wt 1 z w : ℝ) : ℂ) * amp w)
      + I * (((wt 0 z w : ℝ) : ℂ) * amp w)) w := by
  have h1 : HasDerivAt (fun w : ℝ => I * (w : ℂ)) I w := by
    simpa using (hasDerivAt_id w).ofReal_comp.const_mul I
  have h := (h1.mul (hasDerivAt_base w)).mul
    ((hasDerivAt_wt_w z w).ofReal_comp.mul (hasDerivAt_amp w))
  unfold prim
  convert! h using 1
  have hb := base_ne w
  have e1 : ((wt 1 z w : ℝ) : ℂ) = (w : ℂ) ^ 2 * ((wt 0 z w : ℝ) : ℂ) := by simp [wt]
  have e2 : ((wt 2 z w : ℝ) : ℂ) = (w : ℂ) ^ 4 * ((wt 0 z w : ℝ) : ℂ) := by simp [wt]
  simp only [Pi.mul_apply]
  rw [e1, e2]
  field_simp
  simp only [base, ofReal_neg, ofReal_mul, ofReal_ofNat]
  ring_nf
  simp only [I_sq]
  ring

lemma norm_base_le (w : ℝ) : ‖base w‖ ≤ 1 + w ^ 2 / 2 := by
  have h := Complex.norm_le_abs_re_add_abs_im (base w)
  rwa [base_re, base_im, abs_one, abs_of_nonneg (by positivity)] at h

lemma wt_succ (k : ℕ) (z w : ℝ) : wt (k + 1) z w = w ^ 2 * wt k z w := by
  unfold wt; ring

lemma continuous_prim (z : ℝ) : Continuous (prim z) :=
  continuous_iff_continuousAt.2 fun w => (hasDerivAt_prim z w).continuousAt

lemma norm_prim_le (z w : ℝ) : ‖prim z w‖ ≤ wt 0 z w + 2 * wt 1 z w + wt 2 z w := by
  have h0 := wt_nonneg 0 z w
  have h1 := norm_wt_mul_amp_le 0 z w
  have h2 := norm_base_le w
  rw [wt_succ 1, wt_succ 0]
  unfold prim
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |w| * ‖base w‖ * ‖((wt 0 z w : ℝ) : ℂ) * amp w‖
      ≤ |w| * (1 + w ^ 2 / 2) * wt 0 z w := by gcongr
    _ ≤ (1 + 2 * w ^ 2 + w ^ 2 * w ^ 2) * wt 0 z w := by
        gcongr
        have := sq_abs w
        nlinarith [sq_nonneg (|w| - 1), abs_nonneg w, sq_nonneg (|w| * (|w| - 1)), sq_nonneg (|w| ^ 2)]
    _ = _ := by ring

/-- The Laplace integrals satisfy the relation equivalent to Bessel's equation. -/
lemma lap_relation {z : ℝ} (hz : 0 < z) :
    z * lap 2 z - (2 * I * z + 1) * lap 1 z + I * lap 0 z = 0 := by
  have i0 := integrable_wt_mul_amp 0 hz
  have i1 := integrable_wt_mul_amp 1 hz
  have i2 := integrable_wt_mul_amp 2 hz
  have j2 := i2.const_mul (z : ℂ)
  have j1 := i1.const_mul (2 * I * z + 1)
  have j0 := i0.const_mul I
  have hint := (j2.sub j1).add j0
  have hprim : IntegrableOn (prim z) (Ioi 0) :=
    (((integrable_wt 0 hz).add ((integrable_wt 1 hz).const_mul 2)).add (integrable_wt 2 hz)).mono'
      (continuous_prim z).aestronglyMeasurable
      (Eventually.of_forall fun w => norm_prim_le z w)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun w _ => hasDerivAt_prim z w) hint hprim
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun w _ => hasDerivAt_prim z w) hint hlim
  have h0 : prim z 0 = 0 := by simp [prim]
  have a := integral_add (j2.sub j1) j0
  have b := integral_sub j2 j1
  simp only [Pi.sub_apply] at a
  rw [h0, sub_zero, a, b] at h
  simp only [integral_const_mul] at h
  exact h

lemma amp_zero : amp 0 = 1 := by simp [amp, base]

lemma norm_amp_sub_one_le {w : ℝ} (hw : 0 ≤ w) : ‖amp w - 1‖ ≤ w ^ 2 / 2 := by
  have h := (convex_Icc (0 : ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le (C := w / 2)
    (f := amp) (f' := fun x => -(I * x / 2) * amp x / base x)
    (fun x _ => (hasDerivAt_amp x).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_div, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hx.1, Complex.norm_ofNat]
      have h1 := norm_amp_le_one x
      have h2 := one_le_norm_base x
      calc x / 2 * ‖amp x‖ / ‖base x‖ ≤ w / 2 * 1 / 1 := by
            have := hx.1; have := hx.2
            gcongr
        _ = w / 2 := by ring)
    (left_mem_Icc.2 hw) (right_mem_Icc.2 hw)
  rw [amp_zero, sub_zero, Real.norm_of_nonneg hw] at h
  linarith [h, sq w]

/-- Gaussian moments. -/
def mom (k : ℕ) : ℝ := 1 / 2 * Real.Gamma (k + 1 / 2)

lemma mom_pos (k : ℕ) : 0 < mom k := by
  unfold mom
  have := Real.Gamma_pos_of_pos (s := (k : ℝ) + 1 / 2) (by positivity)
  positivity

lemma integral_wt (k : ℕ) {z : ℝ} (hz : 0 < z) :
    ∫ w in Ioi (0 : ℝ), wt k z w = mom k * z ^ (-((k : ℝ) + 1 / 2)) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := z)
    (by norm_num) (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
                      linarith) hz
  have e : ((((2 * k : ℕ) : ℝ)) + 1) / 2 = k + 1 / 2 := by push_cast; ring
  simp only [Real.rpow_natCast, Real.rpow_ofNat, neg_div, e] at h
  unfold wt mom
  rw [h]; ring

lemma mom_zero : mom 0 = Real.sqrt Real.pi / 2 := by
  unfold mom; rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; ring

lemma norm_lap_le (k : ℕ) {z : ℝ} (hz : 0 < z) :
    ‖lap k z‖ ≤ mom k * z ^ (-((k : ℝ) + 1 / 2)) := by
  rw [← integral_wt k hz]
  exact norm_integral_le_of_norm_le (integrable_wt k hz)
    (Eventually.of_forall fun w => norm_wt_mul_amp_le k z w)

/-- Leading term of the Laplace integral, with its error. -/
lemma norm_lap_zero_sub_le {z : ℝ} (hz : 0 < z) :
    ‖lap 0 z - ((mom 0 * z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ≤ mom 1 * z ^ (-(3 / 2) : ℝ) := by
  have e0 := integral_wt 0 hz
  have e1 := integral_wt 1 hz
  norm_num at e0 e1
  have h2 : ((mom 0 * z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = ∫ w in Ioi (0 : ℝ), ((wt 0 z w : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, e0]
  have i0 : Integrable (fun w : ℝ => ((wt 0 z w : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    (integrable_wt 0 hz).ofReal
  have h3 := integral_sub (integrable_wt_mul_amp 0 hz) i0
  rw [h2, lap, ← h3]
  calc _ ≤ ∫ w in Ioi (0 : ℝ), wt 1 z w := by
        refine norm_integral_le_of_norm_le (integrable_wt 1 hz) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
          wt_succ]
        have := norm_amp_sub_one_le (le_of_lt hw)
        nlinarith [wt_nonneg 0 z w, sq_nonneg w, mul_nonneg (sq_nonneg w) (wt_nonneg 0 z w)]
    _ = _ := by rw [e1]

/-- Normalizing constant `2√2 e^(-iπ/4) / π`. -/
def hc : ℂ := ((2 * Real.sqrt 2 / Real.pi : ℝ) : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * I)

/-- `J₀ + i Y₀` on the positive half-line. -/
def hankel (z : ℝ) : ℂ := hc * (Complex.exp (z * I) * lap 0 z)

/-- The derivative of `hankel`. -/
def hankel' (z : ℝ) : ℂ := hc * (Complex.exp (z * I) * (I * lap 0 z - lap 1 z))

lemma hasDerivAt_expI (z : ℝ) :
    HasDerivAt (fun z : ℝ => Complex.exp (z * I)) (I * Complex.exp (z * I)) z := by
  have h := ((hasDerivAt_id z).ofReal_comp.mul_const I).cexp
  convert! h using 1
  simp; ring

lemma hasDerivAt_hankel {z : ℝ} (hz : 0 < z) : HasDerivAt hankel (hankel' z) z := by
  have h := ((hasDerivAt_expI z).mul (hasDerivAt_lap 0 hz)).const_mul hc
  convert! h using 1
  unfold hankel'; ring

/-- Bessel's equation of order zero. -/
lemma hasDerivAt_hankel' {z : ℝ} (hz : 0 < z) :
    HasDerivAt hankel' (-(hankel' z / z) - hankel z) z := by
  have h := ((hasDerivAt_expI z).mul
    (((hasDerivAt_lap 0 hz).const_mul I).sub (hasDerivAt_lap 1 hz))).const_mul hc
  convert! h using 1
  have hr := lap_relation hz
  have hz' : (z : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  unfold hankel' hankel
  simp only [Pi.sub_apply, zero_add, one_add_one_eq_two]
  field_simp
  linear_combination (-hc) * hr - hc * z * lap 0 z * I_sq

end SofteningSpring
