module

public import SofteningSpring.Tail
public import SofteningSpring.Transport
public import SofteningSpring.LayerFun

@[expose] public section

/-! # The final layer: the limit velocity as a Wronskian at time `T` -/

open Set Filter Topology MeasureTheory
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

/-- Solutions of `x'' + (L e^(-φ))² x = 0` on the half-line, with `y = x'`. -/
structure Sol (φ : ℝ → ℝ) (L : ℝ) (x y : ℝ → ℝ) : Prop where
  contx : ContinuousOn x (Ici 0)
  conty : ContinuousOn y (Ici 0)
  dx : ∀ t > 0, HasDerivAt x (y t) t
  dy : ∀ t > 0, HasDerivAt y (-(L * Real.exp (-φ t)) ^ 2 * x t) t

/-- The layer variable. -/
def zz (φ : ℝ → ℝ) (u t : ℝ) : ℝ := Real.exp (-(φ t - u))

/-- The approximate bounded solution. -/
def Fl (φ : ℝ → ℝ) (u k t : ℝ) : ℝ := bJ (zz φ u t) + k * g1 (zz φ u t)

/-- Its derivative. -/
def Fl' (φ φ₁ : ℝ → ℝ) (u k t : ℝ) : ℝ :=
  -(φ₁ t * (zz φ u t * dJ (zz φ u t) + k * dg1 (zz φ u t)))

/-- Its second derivative. -/
def Fl'' (φ φ₁ φ₂ : ℝ → ℝ) (u k t : ℝ) : ℝ :=
  -(φ₂ t * (zz φ u t * dJ (zz φ u t) + k * dg1 (zz φ u t)))
    + φ₁ t ^ 2 * (-(zz φ u t ^ 2 * bJ (zz φ u t)) + k * (-(zz φ u t ^ 2 * g1 (zz φ u t))
      + 2 * (φ t - u) * zz φ u t ^ 2 * bJ (zz φ u t) + zz φ u t * dJ (zz φ u t)))

lemma zz_pos (u t : ℝ) : 0 < zz φ u t := Real.exp_pos _

lemma log_zz (u t : ℝ) : Real.log (zz φ u t) = -(φ t - u) := Real.log_exp _

lemma hasDerivAt_zz (h1 : H1 φ φ₁ φ₂ σ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (zz φ u) (-(φ₁ t * zz φ u t)) t := by
  have h := ((h1.deriv1 t ht).sub_const u).neg.exp
  convert! h using 1
  unfold zz; simp only [Pi.neg_apply]; ring

lemma hasDerivAt_Fl (h1 : H1 φ φ₁ φ₂ σ) (u k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Fl φ u k) (Fl' φ φ₁ u k t) t := by
  have hz := zz_pos (φ := φ) u t
  have hd := hasDerivAt_zz h1 u ht
  have h := ((hasDerivAt_bJ hz).comp t hd).add (((hasDerivAt_g1 hz).comp t hd).const_mul k)
  convert! h using 1
  have := hz.ne'
  unfold Fl'; field_simp; ring

lemma hasDerivAt_Fl' (h1 : H1 φ φ₁ φ₂ σ) (u k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Fl' φ φ₁ u k) (Fl'' φ φ₁ φ₂ u k t) t := by
  have hz := zz_pos (φ := φ) u t
  have hd := hasDerivAt_zz h1 u ht
  have h := ((h1.deriv2 t ht).mul (((hasDerivAt_mul_dJ hz).comp t hd).add
    (((hasDerivAt_dg1 hz).comp t hd).const_mul k))).neg
  convert! h using 1
  have := hz.ne'
  unfold Fl''
  simp only [Function.comp_apply, Pi.add_apply, log_zz]
  field_simp; ring

lemma le_two_exp_half (y : ℝ) : y ≤ 2 * Real.exp (y / 2) := by
  have := Real.add_one_le_exp (y / 2); linarith

/-- Size of the slope relative to its value at `T`. -/
lemma slope_rel (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {T t : ℝ} (hT : t₀ ≤ T) (ht : T ≤ t) :
    0 ≤ φ t - φ T ∧ φ₁ t ≤ φ₁ T * Real.exp ((φ t - φ T) / 16) ∧
      φ₁ T ≤ φ₁ t * Real.exp ((φ t - φ T) / 16) := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hy : 0 ≤ φ t - φ T := sub_nonneg.2 (hm hT (hT.trans ht) ht)
  have hgT := hm self_mem_Ici hT hT
  have hδ : δ (φ T) ≤ 1 / 16 := (h2.delta_anti self_mem_Ici hgT hgT).trans hδ0
  have a := h2.slope_pos T hT
  have b := h2.slope_pos t (hT.trans ht)
  have e := abs_le.1 (h2.log_slope h1 hT ht).2
  have e' : δ (φ T) * (φ t - φ T) ≤ (φ t - φ T) / 16 := by nlinarith
  have ea : φ₁ T = Real.exp (Real.log (φ₁ T)) := (Real.exp_log a).symm
  have eb : φ₁ t = Real.exp (Real.log (φ₁ t)) := (Real.exp_log b).symm
  refine ⟨hy, ?_, ?_⟩
  · calc φ₁ t = Real.exp (Real.log (φ₁ t)) := eb
      _ ≤ Real.exp (Real.log (φ₁ T) + (φ t - φ T) / 16) := by
          apply Real.exp_le_exp.2; linarith [e.2]
      _ = _ := by rw [Real.exp_add, ← ea]
  · calc φ₁ T = Real.exp (Real.log (φ₁ T)) := ea
      _ ≤ Real.exp (Real.log (φ₁ t) + (φ t - φ T) / 16) := by
          apply Real.exp_le_exp.2; linarith [e.1]
      _ = _ := by rw [Real.exp_add, ← eb]

/-- The residual of the approximate solution is of second order. -/
lemma residual (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ z ∈ Ioc (0 : ℝ) 1,
      |bJ z| ≤ M ∧ |z * dJ z| ≤ M * z ^ 2 ∧ |g1 z| ≤ M ∧ |dg1 z| ≤ M * z)
    {T t : ℝ} (hT : t₀ ≤ T) (ht : T ≤ t) :
    |Fl'' φ φ₁ φ₂ (φ T) (K (φ T)) t
        + (φ₁ T * Real.exp (φ T) * Real.exp (-φ t)) ^ 2 * Fl φ (φ T) (K (φ T)) t|
      ≤ 3000 * M * δ (φ T) ^ 2 * (φ₁ t ^ 2 * zz φ (φ T) t) := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hgT := hm self_mem_Ici hT hT
  have hgt : φ T ≤ φ t := hm hT (hT.trans ht) ht
  have hδ : δ (φ T) ≤ 1 / 16 := (h2.delta_anti self_mem_Ici hgT hgT).trans hδ0
  have hd0 := h2.delta_pos (φ T) hgT
  have a := h2.slope_pos T hT
  have b := h2.slope_pos t (hT.trans ht)
  obtain ⟨e1, e2⟩ := h2.log_slope h1 hT ht
  have hKo := h2.K_osc _ hgT _ hgt
  have hK1 := h2.K_le _ hgT
  have hK2 : |K (φ t)| ≤ δ (φ T) := (h2.K_le _ (hgT.trans hgt)).trans
    (h2.delta_anti hgT (hgT.trans hgt) hgt)
  set y := φ t - φ T with hy
  have hy0 : 0 ≤ y := sub_nonneg.2 hgt
  set E := Real.log (φ₁ t) - Real.log (φ₁ T) with hE
  set k := K (φ T)
  set k' := K (φ t)
  set d := δ (φ T)
  set z := zz φ (φ T) t with hz
  have hzy : z = Real.exp (-y) := rfl
  have hz0 : 0 < z := zz_pos _ _
  have hz1 : z ≤ 1 := by rw [hzy]; exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨b1, b2, b3, b4⟩ := hM z ⟨hz0, hz1⟩
  have hφT : φ₁ T = φ₁ t * Real.exp (-E) := by
    rw [hE, neg_sub, Real.exp_sub, Real.exp_log a, Real.exp_log b]; field_simp
  have hom : φ₁ T * Real.exp (φ T) * Real.exp (-φ t) = φ₁ t * Real.exp (-E) * z := by
    rw [hφT, hzy, mul_assoc _ (Real.exp (φ T)), ← Real.exp_add]; congr 2; rw [hy]; ring
  have hsq : Real.exp (-E) ^ 2 = Real.exp (-2 * E) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have key : Fl'' φ φ₁ φ₂ (φ T) k t
        + (φ₁ T * Real.exp (φ T) * Real.exp (-φ t)) ^ 2 * Fl φ (φ T) k t
      = φ₁ t ^ 2 * (-((k' - k) * (z * dJ z)) - k' * k * dg1 z
        + z ^ 2 * (Real.exp (-2 * E) - 1 + 2 * k * y) * bJ z
        + k * z ^ 2 * (Real.exp (-2 * E) - 1) * g1 z) := by
    rw [hom, mul_pow, mul_pow, hsq]
    unfold Fl'' Fl
    rw [h2.curv t (hT.trans ht)]
    ring
  have hE1 : |E| ≤ y / 16 := e2.trans (by nlinarith)
  have x1 : Real.exp |(-2 * E)| ≤ Real.exp (y / 8) := by
    apply Real.exp_le_exp.2; rw [abs_mul]; norm_num; linarith
  have hyz : y * z ≤ 1 := by
    rw [hzy, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    linarith [Real.add_one_le_exp y]
  have p1 : |(k' - k) * (z * dJ z)| ≤ M * d ^ 2 * z := by
    rw [abs_mul]
    calc _ ≤ d ^ 2 * y * (M * z ^ 2) := by gcongr
      _ = M * d ^ 2 * z * (y * z) := by ring
      _ ≤ M * d ^ 2 * z * 1 := by gcongr
      _ = _ := mul_one _
  have p2 : |k' * k * dg1 z| ≤ M * d ^ 2 * z := by
    rw [abs_mul, abs_mul]
    calc _ ≤ d * d * (M * z) := by gcongr
      _ = _ := by ring
  have hE2 : E ^ 2 ≤ d ^ 2 * y ^ 2 := by rw [← sq_abs, ← mul_pow]; gcongr
  have ex1 : 1 ≤ Real.exp (y / 8) := Real.one_le_exp (by positivity)
  have q3 : |Real.exp (-2 * E) - 1 + 2 * k * y| ≤ 5 * d ^ 2 * y ^ 2 * Real.exp (y / 8) := by
    have e : Real.exp (-2 * E) - 1 + 2 * k * y
        = (Real.exp (-2 * E) - 1 - (-2 * E)) - 2 * (E - k * y) := by ring
    rw [e]
    have h3 := abs_exp_sub_le (-2 * E)
    calc _ ≤ |Real.exp (-2 * E) - 1 - (-2 * E)| + |2 * (E - k * y)| := abs_sub _ _
      _ ≤ 4 * (d ^ 2 * y ^ 2) * Real.exp (y / 8) + d ^ 2 * y ^ 2 * Real.exp (y / 8) := by
          refine add_le_add (h3.trans ?_) ?_
          · have : (-2 * E) ^ 2 = 4 * E ^ 2 := by ring
            rw [this]; gcongr
          · rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]
            have : d ^ 2 * y ^ 2 ≤ d ^ 2 * y ^ 2 * Real.exp (y / 8) :=
              le_mul_of_one_le_right (by positivity) ex1
            linarith
      _ = _ := by ring
  have hz2 : Real.exp (y / 16) * Real.exp (y / 8) * z ≤ 1 := by
    rw [hzy, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
  have p3 : |z ^ 2 * (Real.exp (-2 * E) - 1 + 2 * k * y) * bJ z| ≤ 2560 * (M * d ^ 2 * z) := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hz0 2)]
    calc _ ≤ z ^ 2 * (5 * d ^ 2 * (512 * Real.exp (y / 16)) * Real.exp (y / 8)) * M := by
          have := sq_le_exp hy0
          gcongr
          exact q3.trans (by gcongr)
      _ = 2560 * (M * d ^ 2 * z) * (Real.exp (y / 16) * Real.exp (y / 8) * z) := by ring
      _ ≤ 2560 * (M * d ^ 2 * z) * 1 := by gcongr
      _ = _ := mul_one _
  have q4 : |Real.exp (-2 * E) - 1| ≤ 2 * d * y * Real.exp (y / 8) := by
    have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-2 * E : ℝ) : ℂ) 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
      Nat.cast_one, div_one, zero_add, Complex.norm_real, Real.norm_eq_abs] at h3
    have e : Complex.exp ((-2 * E : ℝ) : ℂ) - 1 = ((Real.exp (-2 * E) - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h3
    refine h3.trans ?_
    have : |(-2 * E)| ≤ 2 * d * y := by rw [abs_mul]; norm_num; linarith
    gcongr
  have hz3 : y * Real.exp (y / 8) * z ≤ 2 := by
    calc _ ≤ 2 * Real.exp (y / 2) * Real.exp (y / 8) * z := by
          have := le_two_exp_half y; gcongr
      _ = 2 * Real.exp (y / 2 + y / 8 + -y) := by
          rw [hzy, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ = 2 := mul_one _
  have p4 : |k * z ^ 2 * (Real.exp (-2 * E) - 1) * g1 z| ≤ 4 * (M * d ^ 2 * z) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hz0 2)]
    calc _ ≤ d * z ^ 2 * (2 * d * y * Real.exp (y / 8)) * M := by gcongr
      _ = 2 * (M * d ^ 2 * z) * (y * Real.exp (y / 8) * z) := by ring
      _ ≤ 2 * (M * d ^ 2 * z) * 2 := by gcongr
      _ = _ := by ring
  rw [key, abs_mul, abs_of_pos (pow_pos b 2)]
  have tot : |-((k' - k) * (z * dJ z)) - k' * k * dg1 z
        + z ^ 2 * (Real.exp (-2 * E) - 1 + 2 * k * y) * bJ z
        + k * z ^ 2 * (Real.exp (-2 * E) - 1) * g1 z| ≤ 3000 * (M * d ^ 2 * z) := by
    have hpos : 0 ≤ M * d ^ 2 * z := by positivity
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_neg _).le.trans p1) p2)) p3)) p4).trans ?_)
    linarith
  calc _ ≤ φ₁ t ^ 2 * (3000 * (M * d ^ 2 * z)) := by gcongr
    _ = _ := by ring

/-- Growth of solutions after time `T`. -/
lemma sol_growth (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {T : ℝ} (hT : t₀ ≤ T) {x y : ℝ → ℝ} (hs : Sol φ (φ₁ T * Real.exp (φ T)) x y)
    {t : ℝ} (ht : T ≤ t) :
    |x t| ≤ 32 * Real.exp 512 * (|x T| + |y T| / φ₁ T) * Real.exp ((φ t - φ T) / 16) ∧
    |y t| ≤ 2 * Real.exp 512 * (|x T| + |y T| / φ₁ T) * φ₁ T := by
  have hT0 := h2.t0_pos.trans_le hT
  set d := φ₁ T with hd
  have a : 0 < d := h2.slope_pos T hT
  have hpos : ∀ s ∈ Icc T t, 0 < s := fun s hs => hT0.trans_le hs.1
  have hS : ∀ s ∈ Icc T t, 0 ≤ d * (s - T) ∧
      1 + d * (s - T) ≤ 16 * Real.exp ((φ s - φ T) / 16) := by
    intro s hs'
    refine ⟨mul_nonneg a.le (sub_nonneg.2 hs'.1), ?_⟩
    have h := le_of_deriv_nonneg (f := fun r => 16 * Real.exp ((φ r - φ T) / 16) - d * (r - T))
      (f' := fun r => φ₁ r * Real.exp ((φ r - φ T) / 16) - d) hs'.1
      (fun r hr => by
        have hr0 := hT0.trans_le hr.1
        have h := ((((h1.deriv1 r hr0).sub_const (φ T)).div_const 16).exp.const_mul 16).sub
          (((hasDerivAt_id r).sub_const T).const_mul d)
        convert! h using 1
        ring)
      (fun r hr => by
        have := (slope_rel h1 h2 hδ0 hT hr.1).2.2
        linarith)
    simp only [sub_self, zero_div, Real.exp_zero, mul_one, mul_zero, sub_zero] at h
    linarith
  have hω : ∀ s, d * Real.exp (φ T) * Real.exp (-φ s) = d * Real.exp (-(φ s - φ T)) := by
    intro s; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hβ : ∀ s ∈ Icc T t, HasDerivAt (fun s => y s / d)
      (-(d * Real.exp (-(φ s - φ T)) ^ 2 * x s)) s := by
    intro s hs'
    have h := (hs.dy s (hpos s hs')).div_const d
    rw [hω] at h
    convert! h using 1
    field_simp
  have hα : ∀ s ∈ Icc T t, HasDerivAt (fun s => x s - d * (s - T) * (y s / d))
      (d * (s - T) * (d * Real.exp (-(φ s - φ T)) ^ 2 * x s)) s := by
    intro s hs'
    have h := (hs.dx s (hpos s hs')).sub
      ((((hasDerivAt_id s).sub_const T).const_mul d).mul (hβ s hs'))
    convert! h using 1
    simp only [id]
    field_simp; ring
  have hG : ∀ s ∈ Icc T t, HasDerivAt (fun s => -(256 * Real.exp (-(φ s - φ T))))
      (256 * (φ₁ s * Real.exp (-(φ s - φ T)))) s := by
    intro s hs'
    have h := ((((h1.deriv1 s (hpos s hs')).sub_const (φ T)).neg.exp).const_mul 256).neg
    convert! h using 1
    simp only [Pi.neg_apply]; ring
  have hxb : ∀ s ∈ Icc T t, |x s| ≤ (1 + d * (s - T))
      * (|x s - d * (s - T) * (y s / d)| + |y s / d|) := by
    intro s hs'
    have h0 := (hS s hs').1
    have e : x s = (x s - d * (s - T) * (y s / d)) + d * (s - T) * (y s / d) := by ring
    calc |x s| ≤ |x s - d * (s - T) * (y s / d)| + |d * (s - T) * (y s / d)| := by
          nth_rewrite 1 [e]; exact abs_add_le _ _
      _ = |x s - d * (s - T) * (y s / d)| + d * (s - T) * |y s / d| := by
          rw [abs_mul (d * (s - T)), abs_of_nonneg h0]
      _ ≤ _ := by
          nlinarith [abs_nonneg (x s - d * (s - T) * (y s / d)), abs_nonneg (y s / d)]
  have hc : ∀ s ∈ Icc T t, (1 + d * (s - T)) * (d * Real.exp (-(φ s - φ T)) ^ 2 * |x s|)
      ≤ 256 * (φ₁ s * Real.exp (-(φ s - φ T)))
        * (|x s - d * (s - T) * (y s / d)| + |y s / d|) := by
    intro s hs'
    obtain ⟨h0, hS1⟩ := hS s hs'
    obtain ⟨y0, _, r2⟩ := slope_rel h1 h2 hδ0 hT hs'.1
    have b := h2.slope_pos s (hT.trans hs'.1)
    set N := |x s - d * (s - T) * (y s / d)| + |y s / d| with hN
    have hN0 : 0 ≤ N := by positivity
    set q := φ s - φ T
    calc _ ≤ (1 + d * (s - T)) * (d * Real.exp (-q) ^ 2 * ((1 + d * (s - T)) * N)) := by
          gcongr; exact hxb s hs'
      _ ≤ (16 * Real.exp (q / 16)) * ((φ₁ s * Real.exp (q / 16)) * Real.exp (-q) ^ 2
            * ((16 * Real.exp (q / 16)) * N)) := by gcongr
      _ = 256 * (φ₁ s * Real.exp (-q)) * N
            * (Real.exp (q / 16) * Real.exp (q / 16) * Real.exp (q / 16) * Real.exp (-q)) := by ring
      _ ≤ 256 * (φ₁ s * Real.exp (-q)) * N * 1 := by
          gcongr
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := mul_one _
  have hx0 : ∀ s, 0 ≤ d * Real.exp (-(φ s - φ T)) ^ 2 * |x s| := fun s => by positivity
  have h := (transport (B := 256) ht hα hβ hG
    (fun s hs' => by
      have := h2.slope_pos s (hT.trans hs'.1); positivity)
    (fun s hs' => by
      refine le_trans ?_ (hc s hs')
      have h0 := (hS s hs').1
      rw [abs_mul, abs_of_nonneg h0, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [hx0 s])
    (fun s hs' => by
      refine le_trans ?_ (hc s hs')
      have h0 := (hS s hs').1
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [hx0 s])
    (by
      have := Real.exp_pos (-(φ t - φ T))
      simp only [sub_self, neg_zero, Real.exp_zero]; linarith)).1 t (right_mem_Icc.2 ht)
  simp only [sub_self, mul_zero, zero_mul, sub_zero] at h
  norm_num at h
  rw [abs_div (y T), abs_of_pos a] at h
  have hX : 0 ≤ |x T| + |y T| / d := by positivity
  have hS1 := (hS t (right_mem_Icc.2 ht)).2
  constructor
  · calc |x t| ≤ _ := hxb t (right_mem_Icc.2 ht)
      _ ≤ (16 * Real.exp ((φ t - φ T) / 16)) * (2 * Real.exp 512 * (|x T| + |y T| / d)) := by
          gcongr
      _ = _ := by ring
  · have h3 : |y t / d| ≤ 2 * Real.exp 512 * (|x T| + |y T| / d) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) h
    rwa [abs_div, abs_of_pos a, div_le_iff₀ a] at h3

/-- The limit velocity exists and is a Wronskian at time `T`, up to second order. -/
theorem layer_velocity : ∃ C, 0 < C ∧ ∀ {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}
    (_ : H1 φ φ₁ φ₂ σ) (_ : H2 φ φ₁ φ₂ K δ t₀ D) (_ : δ (φ t₀) ≤ 1 / 16)
    {T : ℝ} (_ : t₀ ≤ T) {x y : ℝ → ℝ} (_ : Sol φ (φ₁ T * Real.exp (φ T)) x y),
    ∃ v, Tendsto y atTop (𝓝 v) ∧
      |v - (y T * (bJ 1 + K (φ T) * g1 1) + φ₁ T * x T * (dJ 1 + K (φ T) * dg1 1))|
        ≤ C * δ (φ T) ^ 2 * (φ₁ T * |x T| + |y T|) := by
  obtain ⟨M, hM1, hM, hg0⟩ := layer_bounds
  refine ⟨192000 * M * Real.exp 512, by positivity, ?_⟩
  intro φ φ₁ φ₂ K δ σ t₀ D h1 h2 hδ0 T hT x y hs
  have hT0 := h2.t0_pos.trans_le hT
  have a : 0 < φ₁ T := h2.slope_pos T hT
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hgT := hm self_mem_Ici hT hT
  have hd0 := h2.delta_pos (φ T) hgT
  set u := φ T with hu
  set d := φ₁ T with hd
  set k := K u with hk
  set X := |x T| + |y T| / d with hX
  have hX0 : 0 ≤ X := by positivity
  set B := Real.exp 512 with hB
  have hB0 : 0 < B := Real.exp_pos _
  have hω : ∀ s, d * Real.exp u * Real.exp (-φ s) = d * Real.exp (-(φ s - u)) := by
    intro s; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hgrow := fun t (ht : T ≤ t) => sol_growth h1 h2 hδ0 hT hs ht
  -- existence of the limit
  have hint : IntegrableOn (fun t => -(d * Real.exp u * Real.exp (-φ t)) ^ 2 * x t) (Ioi T) := by
    have hi := (integral_slope_exp h1 h2 (c := 1) one_pos hT).1
    refine (hi.const_mul (32 * B * X * d)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := hT0.trans ht
      exact ((((h1.deriv1 t ht0).continuousAt.neg.rexp.const_mul _).pow 2).neg.mul
        (hs.dx t ht0).continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : T ≤ t := le_of_lt ht
      obtain ⟨y0, _, r2⟩ := slope_rel h1 h2 hδ0 hT ht'
      have b := h2.slope_pos t (hT.trans ht')
      have hx := (hgrow t ht').1
      rw [hω, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), one_mul]
      set q := φ t - u
      calc _ ≤ (d * Real.exp (-q)) ^ 2 * (32 * B * X * Real.exp (q / 16)) := by gcongr
        _ = 32 * B * X * d * (d * (Real.exp (-q) ^ 2 * Real.exp (q / 16))) := by ring
        _ ≤ 32 * B * X * d * ((φ₁ t * Real.exp (q / 16)) * (Real.exp (-q) ^ 2
              * Real.exp (q / 16))) := by gcongr
        _ = 32 * B * X * d * (φ₁ t * Real.exp (-q)
              * (Real.exp (q / 16) * Real.exp (q / 16) * Real.exp (-q))) := by ring
        _ ≤ 32 * B * X * d * (φ₁ t * Real.exp (-q) * 1) := by
            gcongr
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_one_iff.2 (by linarith)
        _ = _ := by rw [mul_one]
  have hv := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t (ht : t ∈ Ioi T) => hs.dy t (hT0.trans ht)) hint
  set v := limUnder atTop y with hvdef
  refine ⟨v, hv, ?_⟩
  -- the Wronskian
  set W : ℝ → ℝ := fun t => y t * Fl φ u k t - x t * Fl' φ φ₁ u k t with hW
  have hzT : zz φ u T = 1 := by simp [zz, hu]
  have hWT : W T = y T * (bJ 1 + k * g1 1) + d * x T * (dJ 1 + k * dg1 1) := by
    simp only [hW, Fl, Fl', hzT]; ring
  have hWd : ∀ t ∈ Ici T, HasDerivAt W
      (-(x t * (Fl'' φ φ₁ φ₂ u k t + (d * Real.exp u * Real.exp (-φ t)) ^ 2 * Fl φ u k t))) t := by
    intro t ht
    have ht0 := hT0.trans_le ht
    have h := ((hs.dy t ht0).mul (hasDerivAt_Fl h1 u k ht0)).sub
      ((hs.dx t ht0).mul (hasDerivAt_Fl' h1 u k ht0))
    convert! h using 1
    ring
  set A := 96000 * M * B * X * δ u ^ 2 * d with hA
  have hA0 : 0 ≤ A := by positivity
  have hgd : ∀ t ∈ Ici T, HasDerivAt (fun t => -(2 * A * Real.exp (-((φ t - u) / 2))))
      (A * (φ₁ t * Real.exp (-((φ t - u) / 2)))) t := by
    intro t ht
    have h := ((((h1.deriv1 t (hT0.trans_le ht)).sub_const u).div_const 2).neg.exp.const_mul
      (2 * A)).neg
    convert! h using 1
    simp only [Pi.neg_apply]; ring
  have hbd : ∀ t ∈ Ici T, |W t - W T| ≤ 2 * A := by
    intro t ht
    have h := abs_sub_le_of_abs_deriv_le ht (fun s hs' => hWd s hs'.1) (fun s hs' => hgd s hs'.1)
      (fun s hs' => by
        have hs1 : T ≤ s := hs'.1
        obtain ⟨y0, r1, _⟩ := slope_rel h1 h2 hδ0 hT hs1
        have b := h2.slope_pos s (hT.trans hs1)
        have hx := (hgrow s hs1).1
        have hr := residual h1 h2 hδ0 hM1 hM hT hs1
        rw [abs_neg, abs_mul]
        have hzq : zz φ u s = Real.exp (-(φ s - u)) := rfl
        rw [hzq] at hr
        set q := φ s - u
        calc _ ≤ (32 * B * X * Real.exp (q / 16)) * (3000 * M * δ u ^ 2
                * (φ₁ s ^ 2 * Real.exp (-q))) := by gcongr
          _ = 96000 * M * B * X * δ u ^ 2 * (φ₁ s * (φ₁ s * (Real.exp (q / 16)
                * Real.exp (-q)))) := by ring
          _ ≤ 96000 * M * B * X * δ u ^ 2 * (φ₁ s * ((d * Real.exp (q / 16)) * (Real.exp (q / 16)
                * Real.exp (-q)))) := by gcongr
          _ = A * (φ₁ s * (Real.exp (q / 16) * Real.exp (q / 16) * Real.exp (-q))) := by
              rw [hA]; ring
          _ ≤ A * (φ₁ s * Real.exp (-(q / 2))) := by
              gcongr
              rw [← Real.exp_add, ← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith))
    have e := Real.exp_pos (-((φ t - u) / 2))
    have eT : φ T - u = 0 := sub_self _
    simp only [eT, zero_div, neg_zero, Real.exp_zero] at h
    nlinarith
  -- its limit
  have hz0 : Tendsto (zz φ u) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => zz_pos _ _⟩
    have := tendsto_exp_neg_mul h2 one_pos u
    exact this.congr fun t => by rw [one_mul]; rfl
  have hF : Tendsto (Fl φ u k) atTop (𝓝 1) := by
    have := (tendsto_bJ_zero.comp hz0).add ((hg0.comp hz0).const_mul k)
    rw [mul_zero, add_zero] at this
    exact this
  have hxF : Tendsto (fun t => x t * Fl' φ φ₁ u k t) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul h2 (c := 1 / 2) (by norm_num) u).const_mul
      (32 * B * X * d * (M + |k| * M))
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop T] with t ht
    obtain ⟨y0, r1, _⟩ := slope_rel h1 h2 hδ0 hT ht
    have b := h2.slope_pos t (hT.trans ht)
    have hx := (hgrow t ht).1
    have hzq : zz φ u t = Real.exp (-(φ t - u)) := rfl
    have hz1 : zz φ u t ≤ 1 := by rw [hzq]; exact Real.exp_le_one_iff.2 (by linarith)
    have hzp := zz_pos (φ := φ) u t
    obtain ⟨_, b2, _, b4⟩ := hM _ ⟨hzp, hz1⟩
    have hP : |zz φ u t * dJ (zz φ u t) + k * dg1 (zz φ u t)| ≤ (M + |k| * M) * zz φ u t := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul k]
      have : M * zz φ u t ^ 2 ≤ M * zz φ u t := by
        have : zz φ u t ^ 2 ≤ zz φ u t := by nlinarith
        gcongr
      have := mul_le_mul_of_nonneg_left b4 (abs_nonneg k)
      linarith
    rw [Real.norm_eq_abs, abs_mul, Fl', abs_neg, abs_mul, abs_of_pos b]
    rw [hzq] at hP ⊢
    set q := φ t - u
    calc _ ≤ (32 * B * X * Real.exp (q / 16)) * ((d * Real.exp (q / 16))
            * ((M + |k| * M) * Real.exp (-q))) := by gcongr
      _ = 32 * B * X * d * (M + |k| * M) * (Real.exp (q / 16) * Real.exp (q / 16)
            * Real.exp (-q)) := by ring
      _ ≤ 32 * B * X * d * (M + |k| * M) * Real.exp (-(1 / 2 * q)) := by
          gcongr
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
  have hWl : Tendsto W atTop (𝓝 v) := by
    have := (hv.mul hF).sub hxF
    simpa using this
  rw [← hWT]
  refine (le_of_tendsto (hWl.sub_const (W T)).abs
    ((eventually_ge_atTop T).mono fun t ht => hbd t ht)).trans (le_of_eq ?_)
  have hXd : X * d = d * |x T| + |y T| := by rw [hX]; field_simp
  rw [← hXd, hA]; ring

end SofteningSpring
