module

public import SofteningSpring.HankelLimits

@[expose] public section

/-! # The real functions `J₀`, `Y₀` and what the proof needs about them -/

open Complex MeasureTheory Set Filter Topology
noncomputable section

namespace SofteningSpring

/-- `J₀` on the positive half-line. -/
def bJ (z : ℝ) : ℝ := (hankel z).re
/-- `Y₀` on the positive half-line. -/
def bY (z : ℝ) : ℝ := (hankel z).im
/-- `J₀'`. -/
def dJ (z : ℝ) : ℝ := (hankel' z).re
/-- `Y₀'`. -/
def dY (z : ℝ) : ℝ := (hankel' z).im

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h)

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h)

lemma hasDerivAt_bJ {z : ℝ} (hz : 0 < z) : HasDerivAt bJ (dJ z) z :=
  hasDerivAt_re (hasDerivAt_hankel hz)

lemma hasDerivAt_bY {z : ℝ} (hz : 0 < z) : HasDerivAt bY (dY z) z :=
  hasDerivAt_im (hasDerivAt_hankel hz)

lemma hasDerivAt_dJ {z : ℝ} (hz : 0 < z) : HasDerivAt dJ (-(dJ z / z) - bJ z) z := by
  have h := hasDerivAt_re (hasDerivAt_hankel' hz)
  rwa [Complex.sub_re, Complex.neg_re, Complex.div_ofReal_re] at h

lemma hasDerivAt_dY {z : ℝ} (hz : 0 < z) : HasDerivAt dY (-(dY z / z) - bY z) z := by
  have h := hasDerivAt_im (hasDerivAt_hankel' hz)
  rwa [Complex.sub_im, Complex.neg_im, Complex.div_ofReal_im] at h

lemma tendsto_bJ_zero : Tendsto bJ (𝓝[>] 0) (𝓝 1) := by
  have h := (Complex.continuous_re.tendsto _).comp tendsto_hankel_zero
  rw [Complex.one_re] at h
  refine h.congr fun z => ?_
  have e : (2 * I / Real.pi * (Real.log z - Real.log 2 + Real.eulerMascheroniConstant) : ℂ)
      = ((2 / Real.pi * (Real.log z - Real.log 2 + Real.eulerMascheroniConstant) : ℝ) : ℂ) * I := by
    push_cast; ring
  simp only [Function.comp_apply]
  rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero, bJ]

lemma tendsto_bY_zero : Tendsto (fun z => bY z
    - 2 / Real.pi * (Real.log z - Real.log 2 + Real.eulerMascheroniConstant)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_im.tendsto _).comp tendsto_hankel_zero
  rw [Complex.one_im] at h
  refine h.congr fun z => ?_
  have e : (2 * I / Real.pi * (Real.log z - Real.log 2 + Real.eulerMascheroniConstant) : ℂ)
      = ((2 / Real.pi * (Real.log z - Real.log 2 + Real.eulerMascheroniConstant) : ℝ) : ℂ) * I := by
    push_cast; ring
  simp only [Function.comp_apply]
  rw [e, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, bY]

lemma two_I_div_pi : (2 * I / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) * I := by push_cast; ring

lemma tendsto_mul_dJ_zero : Tendsto (fun z => z * dJ z) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto _).comp tendsto_mul_hankel'_zero
  rw [two_I_div_pi, Complex.re_ofReal_mul, Complex.I_re, mul_zero] at h
  exact h.congr fun z => by simp only [Function.comp_apply, Complex.re_ofReal_mul, dJ]

lemma tendsto_mul_dY_zero : Tendsto (fun z => z * dY z) (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
  have h := (Complex.continuous_im.tendsto _).comp tendsto_mul_hankel'_zero
  rw [two_I_div_pi, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h
  exact h.congr fun z => by simp only [Function.comp_apply, Complex.im_ofReal_mul, dY]

/-- Mean value inequality starting from a limit at zero. -/
lemma abs_sub_le_of_tendsto_zero {f f' : ℝ → ℝ} {l C z : ℝ} (hz : 0 < z)
    (hf : ∀ x ∈ Ioc 0 z, HasDerivAt f (f' x) x) (hC : ∀ x ∈ Ioc 0 z, |f' x| ≤ C)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) : |f z - l| ≤ C * z := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z ⟨hz, le_rfl⟩)
  have h1 : Tendsto (fun y => |f z - f y|) (𝓝[>] 0) (𝓝 |f z - l|) := (hl.const_sub _).abs
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hz] with y hy
  have h := (convex_Icc y z).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C) (f := f)
    (f' := f') (fun x (hx : x ∈ Icc y z) => (hf x ⟨hy.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt)
    (fun x hx => hC x ⟨hy.1.trans_le hx.1, hx.2⟩) (left_mem_Icc.2 hy.2) (right_mem_Icc.2 hy.2)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith [hy.2])] at h
  exact h.trans (by have := hy.1; gcongr; linarith)

/-- `J₀` is bounded on `(0, 1]`. -/
lemma exists_bJ_bound : ∃ M, 1 ≤ M ∧ ∀ z ∈ Ioc (0 : ℝ) 1, |bJ z| ≤ M := by
  have h := tendsto_bJ_zero.abs
  rw [abs_one] at h
  obtain ⟨r, hr, hr2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.1
    (h.eventually (gt_mem_nhds (one_lt_two (α := ℝ)))))
  have hr0 : (0 : ℝ) < r := hr
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r) (b := 1)).exists_bound_of_continuousOn (f := bJ)
    (fun x hx => (hasDerivAt_bJ (hr0.trans_le hx.1)).continuousAt.continuousWithinAt)
  refine ⟨max 2 M, le_max_of_le_left one_le_two, fun z hz => ?_⟩
  rcases le_total z r with hzr | hzr
  · exact (le_of_lt (hr2 ⟨hz.1, hzr⟩)).trans (le_max_left _ _)
  · exact (hM z ⟨hzr, hz.2⟩).trans (le_max_right _ _)

/-- `z J₀'(z) = O(z²)` and `J₀(z) = 1 + O(z²)` near zero. -/
lemma exists_bJ_sq_bound : ∃ M, 1 ≤ M ∧ ∀ z ∈ Ioc (0 : ℝ) 1,
    |bJ z| ≤ M ∧ |dJ z| ≤ M * z ∧ |bJ z - 1| ≤ M * z ^ 2 := by
  obtain ⟨M, hM1, hM⟩ := exists_bJ_bound
  have hd : ∀ z ∈ Ioc (0 : ℝ) 1, |dJ z| ≤ M * z := by
    intro z hz
    have h := abs_sub_le_of_tendsto_zero (f := fun z => z * dJ z) (f' := fun z => -(z * bJ z))
      (C := M * z) hz.1 (fun x hx => by
        have h := (hasDerivAt_id x).mul (hasDerivAt_dJ hx.1)
        convert! h using 1
        have := hx.1.ne'
        simp; field_simp; ring)
      (fun x hx => by
        rw [abs_neg, abs_mul, abs_of_pos hx.1, mul_comm]
        have := hM x ⟨hx.1, hx.2.trans hz.2⟩
        have := hx.1.le
        have := hx.2
        gcongr) tendsto_mul_dJ_zero
    rw [sub_zero, abs_mul, abs_of_pos hz.1] at h
    have h' : z * |dJ z| ≤ z * (M * z) := by linarith
    exact le_of_mul_le_mul_left h' hz.1
  refine ⟨M, hM1, fun z hz => ⟨hM z hz, hd z hz, ?_⟩⟩
  have h := abs_sub_le_of_tendsto_zero (C := M * z) hz.1 (fun x hx => hasDerivAt_bJ hx.1)
    (fun x hx => (hd x ⟨hx.1, hx.2.trans hz.2⟩).trans (by have := hx.2; gcongr)) tendsto_bJ_zero
  linarith [h, sq z, mul_assoc M z z]

/-- The amplitude at infinity, `√(2/π) e^(-iπ/4)`. -/
def ampInf : ℂ := hc * (mom 0 : ℂ)

lemma ampInf_eq : ampInf = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)
    * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I) := by
  have hp := Real.pi_pos
  have e : 2 * Real.sqrt 2 / Real.pi * (Real.sqrt Real.pi / 2) = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_div (by norm_num)]
    have h := Real.mul_self_sqrt hp.le
    have h0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp
    linear_combination h
  rw [ampInf, hc, mom_zero, ← e]
  push_cast; ring

/-- Uniform large-argument form of `H` and `H'`. -/
lemma exists_hankel_asymp : ∃ C, 0 < C ∧ ∀ z : ℝ, 0 < z →
    ‖hankel z - ampInf * Complex.exp (z * I) * ((z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖
      ≤ C * z ^ (-(3 / 2) : ℝ) ∧
    ‖hankel' z - I * (ampInf * Complex.exp (z * I) * ((z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))‖
      ≤ C * z ^ (-(3 / 2) : ℝ) := by
  refine ⟨‖hc‖ * (2 * mom 1) + 1, by have := mom_pos 1; positivity, fun z hz => ?_⟩
  have h0 := norm_lap_zero_sub_le hz
  have h1 := norm_lap_le 1 hz
  norm_num at h1
  have hm := mom_pos 1
  have hz3 : 0 < z ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hz _
  have he : ‖Complex.exp (z * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I z
  set R := lap 0 z - ((mom 0 * z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) with hR
  constructor
  · have e : hankel z - ampInf * Complex.exp (z * I) * ((z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
        = hc * (Complex.exp (z * I) * R) := by
      rw [hR, hankel, ampInf]; push_cast; ring
    rw [e, norm_mul, norm_mul, he, one_mul]
    calc _ ≤ ‖hc‖ * (mom 1 * z ^ (-(3 / 2) : ℝ)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg hc) (mul_pos hm hz3).le]
  · have e : hankel' z - I * (ampInf * Complex.exp (z * I) * ((z ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
        = hc * (Complex.exp (z * I) * (I * R - lap 1 z)) := by
      rw [hR, hankel', ampInf]; push_cast; ring
    rw [e, norm_mul, norm_mul, he, one_mul]
    have h2 : ‖I * R - lap 1 z‖ ≤ 2 * mom 1 * z ^ (-(3 / 2) : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]; linarith
    calc _ ≤ ‖hc‖ * (2 * mom 1 * z ^ (-(3 / 2) : ℝ)) := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg hc]

lemma norm_ampInf_sq : ‖ampInf‖ ^ 2 = 2 / Real.pi := by
  rw [ampInf_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

lemma im_conj_mul (a b : ℂ) : (starRingEnd ℂ a * b).im = a.re * b.im - a.im * b.re := by
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Wronskian of `J₀` and `Y₀`. -/
theorem bessel_wronskian {z : ℝ} (hz : 0 < z) :
    z * (bJ z * dY z - bY z * dJ z) = 2 / Real.pi := by
  set w : ℝ → ℝ := fun z => z * (bJ z * dY z - bY z * dJ z) with hw
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w 0 x := by
    intro x hx
    have h := (hasDerivAt_id x).mul (((hasDerivAt_bJ hx).mul (hasDerivAt_dY hx)).sub
      ((hasDerivAt_bY hx).mul (hasDerivAt_dJ hx)))
    convert! h using 1
    have := ne_of_gt hx
    simp; field_simp; ring
  have hconst : ∀ x ∈ Ioi (0 : ℝ), w x = w z := by
    intro x hx
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have h := (hd y hy).hasFDerivAt.hasFDerivWithinAt (s := Ioi 0)
        rw [h.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
        ext; simp) hx hz
  obtain ⟨C, hC, hb⟩ := exists_hankel_asymp
  have hlim : Tendsto w atTop (𝓝 (2 / Real.pi)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun x : ℝ => (C * ‖ampInf‖ * 2 + C ^ 2) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hinv
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    obtain ⟨h1, h2⟩ := hb x hx0
    set r : ℝ := x ^ (-(1 / 2) : ℝ) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hx0 _
    have hr2 : x * r ^ 2 = 1 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num [Real.rpow_neg_one, hx0.ne']
    have hr3 : x ^ (-(3 / 2) : ℝ) = r ^ 3 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [hr3] at h1 h2
    set a : ℂ := ampInf * Complex.exp (x * I) * (r : ℂ) with ha
    have hna : ‖a‖ = ‖ampInf‖ * r := by
      rw [ha, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    have e : bJ x * dY x - bY x * dJ x = (starRingEnd ℂ (hankel x) * hankel' x).im := by
      rw [im_conj_mul]; rfl
    have e2 : (starRingEnd ℂ a * (I * a)).im = ‖a‖ ^ 2 := by
      rw [im_conj_mul, Complex.I_mul_im, Complex.I_mul_re, Complex.sq_norm, Complex.normSq_apply]
      ring
    have e3 : w x - 2 / Real.pi = x * (starRingEnd ℂ (hankel x - a) * hankel' x
        + starRingEnd ℂ a * (hankel' x - I * a)).im := by
      have : starRingEnd ℂ (hankel x - a) * hankel' x + starRingEnd ℂ a * (hankel' x - I * a)
          = starRingEnd ℂ (hankel x) * hankel' x - starRingEnd ℂ a * (I * a) := by
        rw [map_sub]; ring
      rw [this, Complex.sub_im, e2, ← e, hna, mul_pow, norm_ampInf_sq, hw]
      linear_combination (2 / Real.pi) * hr2
    have hH' : ‖hankel' x‖ ≤ C * r ^ 3 + ‖ampInf‖ * r := by
      have := norm_add_le (hankel' x - I * a) (I * a)
      rw [sub_add_cancel, norm_mul, Complex.norm_I, one_mul, hna] at this
      linarith
    have hr1 : r ≤ 1 := by nlinarith
    rw [e3, Real.norm_eq_abs, abs_mul, abs_of_pos hx0]
    have h5 : |(starRingEnd ℂ (hankel x - a) * hankel' x
        + starRingEnd ℂ a * (hankel' x - I * a)).im|
        ≤ C * r ^ 3 * (C * r ^ 3 + ‖ampInf‖ * r) + ‖ampInf‖ * r * (C * r ^ 3) := by
      refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hna]
      gcongr
    have hA := norm_nonneg ampInf
    calc x * _ ≤ x * (C * r ^ 3 * (C * r ^ 3 + ‖ampInf‖ * r) + ‖ampInf‖ * r * (C * r ^ 3)) := by
          gcongr
      _ = (x * r ^ 2) * r ^ 2 * (C * ‖ampInf‖ * 2 + C ^ 2 * r ^ 2) := by ring
      _ = r ^ 2 * (C * ‖ampInf‖ * 2 + C ^ 2 * r ^ 2) := by rw [hr2, one_mul]
      _ ≤ r ^ 2 * (C * ‖ampInf‖ * 2 + C ^ 2 * 1) := by
          have : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
          gcongr
      _ = _ := by rw [eq_div_iff hx0.ne']; linear_combination (C * ‖ampInf‖ * 2 + C ^ 2) * hr2
  have hcst : Tendsto w atTop (𝓝 (w z)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx using (hconst x hx).symm)
  exact tendsto_nhds_unique hcst hlim

end SofteningSpring
