module

public import SofteningSpring.Comparison
public import SofteningSpring.LayerFun

@[expose] public section

/-! # Matching at time `T` -/

open Set Filter Topology
noncomputable section

namespace SofteningSpring

/-- The parameters `(q, κ, δ)` which occur at time `T`. -/
def MS : Set (ℝ × ℝ × ℝ) := {p | |p.2.1| ≤ p.2.2 ∧ p.2.2 ≤ 1 / 16 ∧
  |p.1 - (1 - p.2.1)| ≤ 900 * p.2.2 ^ 2 ∧ 16 / 17 ≤ p.1 ∧ p.1 ≤ 16 / 15}

/-- `X = x₀ + κ x₁ + O(δ²)`, uniformly. -/
def Ex (X : ℝ × ℝ × ℝ → ℝ) (x₀ x₁ : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ p ∈ MS, |X p - (x₀ + p.2.1 * x₁)| ≤ C * p.2.2 ^ 2

lemma Ex.of_eq {X : ℝ × ℝ × ℝ → ℝ} {x₀ x₁ y₀ y₁ : ℝ} (h : Ex X x₀ x₁) (h0 : x₀ = y₀)
    (h1 : x₁ = y₁) : Ex X y₀ y₁ := h0 ▸ h1 ▸ h

lemma Ex.lin (x₀ x₁ : ℝ) : Ex (fun p => x₀ + p.2.1 * x₁) x₀ x₁ :=
  ⟨0, le_rfl, fun p _ => by simp⟩

lemma Ex.add {X Y : ℝ × ℝ × ℝ → ℝ} {x₀ x₁ y₀ y₁ : ℝ} (hX : Ex X x₀ x₁) (hY : Ex Y y₀ y₁) :
    Ex (fun p => X p + Y p) (x₀ + y₀) (x₁ + y₁) := by
  obtain ⟨C, hC, h⟩ := hX
  obtain ⟨C', hC', h'⟩ := hY
  refine ⟨C + C', by positivity, fun p hp => ?_⟩
  have e : X p + Y p - (x₀ + y₀ + p.2.1 * (x₁ + y₁))
      = (X p - (x₀ + p.2.1 * x₁)) + (Y p - (y₀ + p.2.1 * y₁)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith [h p hp, h' p hp]

lemma Ex.mul {X Y : ℝ × ℝ × ℝ → ℝ} {x₀ x₁ y₀ y₁ : ℝ} (hX : Ex X x₀ x₁) (hY : Ex Y y₀ y₁) :
    Ex (fun p => X p * Y p) (x₀ * y₀) (x₀ * y₁ + x₁ * y₀) := by
  obtain ⟨C, hC, h⟩ := hX
  obtain ⟨C', hC', h'⟩ := hY
  refine ⟨|x₁| * |y₁| + (|x₀| + |x₁|) * C' + C * (|y₀| + |y₁| + C'), by positivity,
    fun p hp => ?_⟩
  obtain ⟨p1, p2, -⟩ := id hp
  have a := h p hp
  have b := h' p hp
  set k := p.2.1
  set d := p.2.2
  have hd0 : 0 ≤ d := (abs_nonneg _).trans p1
  have hk1 : |k| ≤ 1 := by linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hk2 : |k| ^ 2 ≤ d ^ 2 := by gcongr
  have hY : |Y p| ≤ |y₀| + |y₁| + C' := by
    have e : Y p = y₀ + k * y₁ + (Y p - (y₀ + k * y₁)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (b.trans ?_))
    · rw [abs_mul]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) hk1
    · nlinarith
  have hx : |x₀ + k * x₁| ≤ |x₀| + |x₁| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) hk1
  have e : X p * Y p - (x₀ * y₀ + k * (x₀ * y₁ + x₁ * y₀))
      = k ^ 2 * (x₁ * y₁) + (x₀ + k * x₁) * (Y p - (y₀ + k * y₁))
        + (X p - (x₀ + k * x₁)) * Y p := by ring
  rw [e]
  calc _ ≤ |k| ^ 2 * (|x₁| * |y₁|) + |x₀ + k * x₁| * |Y p - (y₀ + k * y₁)|
        + |X p - (x₀ + k * x₁)| * |Y p| := by
        rw [← abs_mul x₁, ← abs_pow, ← abs_mul, ← abs_mul, ← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ d ^ 2 * (|x₁| * |y₁|) + (|x₀| + |x₁|) * (C' * d ^ 2)
        + (C * d ^ 2) * (|y₀| + |y₁| + C') := by gcongr
    _ = _ := by ring

/-- Second-order Taylor bound near `1`. -/
lemma taylor_one {f f' f'' : ℝ → ℝ} (h1 : ∀ z > 0, HasDerivAt f (f' z) z)
    (h2 : ∀ z > 0, HasDerivAt f' (f'' z) z) (hc : ContinuousOn f'' (Ioi 0)) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ Icc (16 / 17 : ℝ) (16 / 15),
      |f q - f 1 - f' 1 * (q - 1)| ≤ C * (q - 1) ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (16 / 17 : ℝ)) (b := 16 / 15)).exists_bound_of_continuousOn
    (hc.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  have hone : (1 : ℝ) ∈ Icc (16 / 17 : ℝ) (16 / 15) := by constructor <;> norm_num
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 hone)
  refine ⟨C, hC0, fun q hq => ?_⟩
  have hsub : uIcc 1 q ⊆ Icc (16 / 17 : ℝ) (16 / 15) := uIcc_subset_Icc hone hq
  have hpos : ∀ z ∈ uIcc 1 q, 0 < z := fun z hz => lt_of_lt_of_le (by norm_num) (hsub hz).1
  have a : ∀ z ∈ uIcc 1 q, ‖f' z - f' 1‖ ≤ C * |q - 1| := by
    intro z hz
    have h := (convex_uIcc 1 q).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (fun x hx => (h2 x (hpos x hx)).hasDerivWithinAt) (fun x hx => hC x (hsub hx))
      left_mem_uIcc hz
    refine h.trans ?_
    rw [Real.norm_eq_abs]
    have := abs_sub_left_of_mem_uIcc hz
    gcongr
  have h := (convex_uIcc 1 q).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C * |q - 1|)
    (f := fun z => f z - f' 1 * z) (f' := fun z => f' z - f' 1)
    (fun x hx => by
      have := (h1 x (hpos x hx)).sub ((hasDerivAt_id x).const_mul (f' 1))
      convert! this.hasDerivWithinAt using 1
      ring) a left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self] at h
  have e : f q - f 1 - f' 1 * (q - 1) = f q - f' 1 * q - (f 1 - f' 1 * 1) := by ring
  rw [e, sq]; exact h

lemma Ex.comp {f f' f'' : ℝ → ℝ} (h1 : ∀ z > 0, HasDerivAt f (f' z) z)
    (h2 : ∀ z > 0, HasDerivAt f' (f'' z) z) (hc : ContinuousOn f'' (Ioi 0)) :
    Ex (fun p => f p.1) (f 1) (-f' 1) := by
  obtain ⟨C, hC, h⟩ := taylor_one h1 h2 hc
  refine ⟨C * 58 ^ 2 + |f' 1| * 900, by positivity, fun p hp => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := id hp
  have a := h p.1 ⟨p4, p5⟩
  set q := p.1
  set k := p.2.1
  set d := p.2.2
  have hd0 : 0 ≤ d := (abs_nonneg _).trans p1
  have hq : |q - 1| ≤ 58 * d := by
    have e : q - 1 = (q - (1 - k)) - k := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    nlinarith
  have hq2 : (q - 1) ^ 2 ≤ (58 * d) ^ 2 := by rw [← sq_abs]; gcongr
  have e : f q - (f 1 + k * -f' 1) = (f q - f 1 - f' 1 * (q - 1)) + f' 1 * (q - (1 - k)) := by
    ring
  rw [e]
  calc _ ≤ |f q - f 1 - f' 1 * (q - 1)| + |f' 1| * |q - (1 - k)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C * (58 * d) ^ 2 + |f' 1| * (900 * d ^ 2) := by
        gcongr; exact a.trans (by gcongr)
    _ = _ := by ring

lemma ex_inv : Ex (fun p => p.1⁻¹) 1 1 := by
  refine ⟨1100, by norm_num, fun p hp => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := id hp
  set q := p.1
  set k := p.2.1
  set d := p.2.2
  have hq0 : 0 < q := by linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans p1
  have hk2 : k ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; gcongr
  have e : q⁻¹ - (1 + k * 1) = (k ^ 2 - (q - (1 - k)) * (1 + k)) / q := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have hk1 : |1 + k| ≤ 17 / 16 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith
  calc _ ≤ |k ^ 2| + |(q - (1 - k)) * (1 + k)| := abs_sub _ _
    _ ≤ d ^ 2 + 900 * d ^ 2 * (17 / 16) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg k)]; gcongr
    _ ≤ 1100 * d ^ 2 * (16 / 17) := by nlinarith [sq_nonneg d]
    _ ≤ _ := by gcongr

lemma ex_sqrt : Ex (fun p => Real.sqrt p.1) 1 (-(1 / 2)) := by
  refine ⟨901, by norm_num, fun p hp => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := id hp
  set q := p.1
  set k := p.2.1
  set d := p.2.2
  have hd0 : 0 ≤ d := (abs_nonneg _).trans p1
  have hk2 : k ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; gcongr
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have hs0 := Real.sqrt_nonneg q
  set s := Real.sqrt q
  have hk := abs_le.1 p1
  have h31 := abs_le.1 p3
  have hpos : 1 / 2 ≤ 1 - k / 2 := by linarith [hk.2]
  have hs1 : 1 / 2 ≤ s := by nlinarith
  have e : (s - (1 + k * -(1 / 2))) * (s + (1 - k / 2)) = (q - (1 - k)) - k ^ 2 / 4 := by
    rw [← hs]; ring
  have h2 : |s - (1 + k * -(1 / 2))| * (s + (1 - k / 2)) ≤ 901 * d ^ 2 := by
    rw [← abs_of_pos (by linarith : 0 < s + (1 - k / 2)), ← abs_mul, e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ k ^ 2 / 4)]
    linarith
  nlinarith [abs_nonneg (s - (1 + k * -(1 / 2)))]

lemma cont_bJ : ContinuousOn bJ (Ioi 0) := fun _ hz =>
  (hasDerivAt_bJ hz).continuousAt.continuousWithinAt
lemma cont_bY : ContinuousOn bY (Ioi 0) := fun _ hz =>
  (hasDerivAt_bY hz).continuousAt.continuousWithinAt
lemma cont_dJ : ContinuousOn dJ (Ioi 0) := fun _ hz =>
  (hasDerivAt_dJ hz).continuousAt.continuousWithinAt
lemma cont_dY : ContinuousOn dY (Ioi 0) := fun _ hz =>
  (hasDerivAt_dY hz).continuousAt.continuousWithinAt

/-- Expansion of a cylinder function and its derivative. -/
lemma ex_cyl {w w' : ℝ → ℝ} (hw : ∀ z > 0, HasDerivAt w (w' z) z)
    (hw' : ∀ z > 0, HasDerivAt w' (-(w' z / z) - w z) z) :
    Ex (fun p => w p.1) (w 1) (-w' 1) ∧ Ex (fun p => w' p.1) (w' 1) (w' 1 + w 1) := by
  have cw : ContinuousOn w (Ioi 0) := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have cw' : ContinuousOn w' (Ioi 0) := fun z hz => (hw' z hz).continuousAt.continuousWithinAt
  have hne : ∀ z ∈ Ioi (0 : ℝ), z ≠ 0 := fun z hz => ne_of_gt hz
  have c1 : ContinuousOn (fun z => -(w' z / z) - w z) (Ioi 0) :=
    ((cw'.div continuousOn_id hne).neg).sub cw
  refine ⟨Ex.comp hw hw' c1, ?_⟩
  refine (Ex.comp (f'' := fun z => -(((-(w' z / z) - w z) * z - w' z) / z ^ 2) - w' z) hw'
    (fun z hz => ?_) ?_).of_eq rfl (by ring)
  · have h := (((hw' z hz).div (hasDerivAt_id z) (ne_of_gt hz)).neg).sub (hw z hz)
    convert! h using 1
    simp
  · exact ((((c1.mul continuousOn_id).sub cw').div (continuousOn_id.pow 2)
      (fun z hz => pow_ne_zero 2 (hne z hz))).neg).sub cw'

/-- The normalised Wronskian of a comparison function with the layer function. -/
def wr (w w' : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt p.1 * ((-(p.1⁻¹ - 1) / 2 * w p.1 - w' p.1) * (bJ 1 + p.2.1 * g1 1)
    + w p.1 * (dJ 1 + p.2.1 * dg1 1))

lemma ex_wr {w w' : ℝ → ℝ} (hw : ∀ z > 0, HasDerivAt w (w' z) z)
    (hw' : ∀ z > 0, HasDerivAt w' (-(w' z / z) - w z) z) :
    Ex (wr w w') (w 1 * dJ 1 - w' 1 * bJ 1)
      (-(1 / 2) * (w 1 * dJ 1 - w' 1 * bJ 1) - w' 1 * g1 1
        - (w 1 / 2 + w' 1 + w 1) * bJ 1 + w 1 * dg1 1 - w' 1 * dJ 1) := by
  obtain ⟨e1, e2⟩ := ex_cyl hw hw'
  have h1 := (((ex_inv.mul (Ex.lin (-(1 / 2)) 0)).add (Ex.lin (1 / 2) 0)).mul e1).add
    (e2.mul (Ex.lin (-1) 0))
  have h := ex_sqrt.mul ((h1.mul (Ex.lin (bJ 1) (g1 1))).add (e1.mul (Ex.lin (dJ 1) (dg1 1))))
  obtain ⟨C, hC, hb⟩ := h.of_eq (y₀ := w 1 * dJ 1 - w' 1 * bJ 1)
    (y₁ := -(1 / 2) * (w 1 * dJ 1 - w' 1 * bJ 1) - w' 1 * g1 1
        - (w 1 / 2 + w' 1 + w 1) * bJ 1 + w 1 * dg1 1 - w' 1 * dJ 1) (by ring) (by ring)
  refine ⟨C, hC, fun p hp => ?_⟩
  have h2 := hb p hp
  have e : wr w w' p = Real.sqrt p.1 * (((p.1⁻¹ * (-(1 / 2) + p.2.1 * 0) + (1 / 2 + p.2.1 * 0))
      * w p.1 + w' p.1 * (-1 + p.2.1 * 0)) * (bJ 1 + p.2.1 * g1 1)
      + w p.1 * (dJ 1 + p.2.1 * dg1 1)) := by unfold wr; ring
  rw [e]; exact h2

lemma g1_one : g1 1 = -dJ 1 - Real.pi / 4 * bY 1 + cE * bJ 1 := by
  unfold g1; rw [Real.log_one]; ring

lemma dg1_one : dg1 1 = dJ 1 + 3 / 2 * bJ 1 - Real.pi / 4 * dY 1 + cE * dJ 1 := by
  unfold dg1; rw [Real.log_one]; ring

/-- The constant `A` of the theorem. -/
def cA : ℝ := (1 + Real.eulerMascheroniConstant - Real.log 2) / 2

/-- The two matching coefficients. -/
theorem match_coeffs : Ex (wr bJ dJ) 0 (-(1 / 2)) ∧
    Ex (wr bY dY) (-(2 / Real.pi)) (-(2 / Real.pi) * cA) := by
  have hW := bessel_wronskian one_pos
  rw [one_mul] at hW
  have hp := Real.pi_pos.ne'
  have hW' : Real.pi * (bJ 1 * dY 1 - bY 1 * dJ 1) = 2 := by rw [hW]; field_simp
  constructor
  · refine (ex_wr (fun z hz => hasDerivAt_bJ hz) (fun z hz => hasDerivAt_dJ hz)).of_eq
      (by ring) ?_
    rw [g1_one, dg1_one]
    linear_combination (-(1 / 4 : ℝ)) * hW'
  · refine (ex_wr (fun z hz => hasDerivAt_bY hz) (fun z hz => hasDerivAt_dY hz)).of_eq
      (by linear_combination -hW) ?_
    rw [g1_one, dg1_one, cA, cE]
    linear_combination (-(1 / 2 + (Real.eulerMascheroniConstant - Real.log 2) / 2)) * hW

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

/-- The Wronskian of a comparison function at time `T`. -/
lemma wr_eq (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {T : ℝ} (hT : t₀ ≤ T) (w w' : ℝ → ℝ) :
    (qf φ φ₁ T, K (φ T), δ (φ T)) ∈ MS ∧
    cmp' φ φ₁ w w' (φ₁ T * Real.exp (φ T)) T * (bJ 1 + K (φ T) * g1 1)
      + φ₁ T * cmp φ w (φ₁ T * Real.exp (φ T)) T * (dJ 1 + K (φ T) * dg1 1)
      = Real.sqrt (φ₁ T) * wr w w' (qf φ φ₁ T, K (φ T), δ (φ T)) := by
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hgT := hm self_mem_Ici hT hT
  obtain ⟨q1, q2, q3⟩ := qf_bounds h1 h2 hδ0 hT
  have hi := integrable_exp_neg h1 h2 hδ0
  have hT0 := h2.t0_pos.trans_le hT
  have a := h2.slope_pos T hT
  refine ⟨⟨h2.K_le _ hgT, (h2.delta_anti self_mem_Ici hgT hgT).trans hδ0, q3, q1, q2⟩, ?_⟩
  have hz : φ₁ T * Real.exp (φ T) * tail φ T = qf φ φ₁ T := rfl
  set q := qf φ φ₁ T with hq
  have hq0 : 0 < q := by linarith
  have ht := tail_pos hi hT0.le
  have hmm : mm φ T = φ₁ T / q := by
    rw [← hz, mm, Real.exp_neg]; field_simp
  have hsd : Real.sqrt (φ₁ T) ^ 2 = φ₁ T := Real.sq_sqrt a.le
  have hsd0 := Real.sqrt_pos.2 a
  have hhh : hh φ T = Real.sqrt q / Real.sqrt (φ₁ T) := by
    have h := hh_sq hi hT0.le
    have h0 := hh_pos hi hT0.le
    rw [hmm] at h
    have e : (Real.sqrt q / Real.sqrt (φ₁ T)) ^ 2 = 1 / (φ₁ T / q) := by
      rw [div_pow, hsd, Real.sq_sqrt hq0.le]; field_simp
    exact (pow_left_inj₀ h0.le (by positivity) two_ne_zero).1 (h.trans e.symm)
  have he : φ₁ T * Real.exp (φ T) * Real.exp (-φ T) = φ₁ T := by
    rw [mul_assoc, ← Real.exp_add]; simp
  unfold cmp' cmp wr
  rw [hz, hhh, hmm, he]
  simp only
  set s := Real.sqrt (φ₁ T)
  rw [← hsd]
  field_simp

end SofteningSpring
