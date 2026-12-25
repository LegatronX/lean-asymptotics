module

public import SofteningSpring.Comparison
public import SofteningSpring.Layer

@[expose] public section

/-! # Transport of the two coefficients from `1/λ` to `T` -/

open Set Filter Topology MeasureTheory Asymptotics
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

/-- Large-argument forms of the four cylinder functions. -/
lemma exists_bessel_asymp : ∃ C, 0 < C ∧ ∀ z : ℝ, 0 < z →
    |bJ z - Real.sqrt (2 / Real.pi) * Real.cos (z - Real.pi / 4) * z ^ (-(1 / 2) : ℝ)|
      ≤ C * z ^ (-(3 / 2) : ℝ) ∧
    |bY z - Real.sqrt (2 / Real.pi) * Real.sin (z - Real.pi / 4) * z ^ (-(1 / 2) : ℝ)|
      ≤ C * z ^ (-(3 / 2) : ℝ) ∧
    |dJ z - -(Real.sqrt (2 / Real.pi) * Real.sin (z - Real.pi / 4) * z ^ (-(1 / 2) : ℝ))|
      ≤ C * z ^ (-(3 / 2) : ℝ) ∧
    |dY z - Real.sqrt (2 / Real.pi) * Real.cos (z - Real.pi / 4) * z ^ (-(1 / 2) : ℝ)|
      ≤ C * z ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_hankel_asymp
  refine ⟨C, hC, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := h z hz
  set S := Real.sqrt (2 / Real.pi)
  set r := z ^ (-(1 / 2) : ℝ)
  have e : ampInf * Complex.exp (z * Complex.I) * ((r : ℝ) : ℂ)
      = ((S * Real.cos (z - Real.pi / 4) * r : ℝ) : ℂ)
        + ((S * Real.sin (z - Real.pi / 4) * r : ℝ) : ℂ) * Complex.I := by
    rw [ampInf_eq, mul_assoc ((S : ℝ) : ℂ), ← Complex.exp_add,
      show ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + z * Complex.I
        = ((z - Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e] at h1 h2
  set p := S * Real.cos (z - Real.pi / 4) * r
  set q := S * Real.sin (z - Real.pi / 4) * r
  have e1 : hankel z - ((p : ℂ) + (q : ℂ) * Complex.I)
      = ((bJ z - p : ℝ) : ℂ) + ((bY z - q : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [bJ, bY]
  have e2 : hankel' z - Complex.I * ((p : ℂ) + (q : ℂ) * Complex.I)
      = ((dJ z - -q : ℝ) : ℂ) + ((dY z - p : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [dJ, dY]
  rw [e1] at h1
  rw [e2] at h2
  have r1 : ∀ a b : ℝ, |a| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := fun a b => by
    have := Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    simpa using this
  have r2 : ∀ a b : ℝ, |b| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := fun a b => by
    have := Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    simpa using this
  exact ⟨(r1 _ _).trans h1, (r2 _ _).trans h1, (r1 _ _).trans h2, (r2 _ _).trans h2⟩

lemma exists_cyl_bound : ∃ C, 0 < C ∧ ∀ z : ℝ, 1 / 2 ≤ z →
    |bJ z| ≤ C * z ^ (-(1 / 2) : ℝ) ∧ |bY z| ≤ C * z ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_bessel_asymp
  refine ⟨Real.sqrt (2 / Real.pi) + 2 * C, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith
  obtain ⟨h1, h2, -, -⟩ := h z hz0
  have hr : 0 < z ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hz0 _
  have e : z ^ (-(3 / 2) : ℝ) ≤ 2 * z ^ (-(1 / 2) : ℝ) := by
    have : z ^ (-(3 / 2) : ℝ) = z ^ (-(1 / 2) : ℝ) * z⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hz0]; norm_num
    rw [this, mul_comm (2 : ℝ)]
    gcongr
    rw [inv_le_comm₀ hz0 two_pos]; linarith
  have key : ∀ f c : ℝ, |c| ≤ 1 → |f - Real.sqrt (2 / Real.pi) * c * z ^ (-(1 / 2) : ℝ)|
      ≤ C * z ^ (-(3 / 2) : ℝ) →
      |f| ≤ (Real.sqrt (2 / Real.pi) + 2 * C) * z ^ (-(1 / 2) : ℝ) := by
    intro f c hc hf
    have e3 : f = (f - Real.sqrt (2 / Real.pi) * c * z ^ (-(1 / 2) : ℝ))
        + Real.sqrt (2 / Real.pi) * c * z ^ (-(1 / 2) : ℝ) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have h5 : |Real.sqrt (2 / Real.pi) * c * z ^ (-(1 / 2) : ℝ)|
        ≤ Real.sqrt (2 / Real.pi) * 1 * z ^ (-(1 / 2) : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hr]
      gcongr
    have h6 : C * z ^ (-(3 / 2) : ℝ) ≤ C * (2 * z ^ (-(1 / 2) : ℝ)) := by gcongr
    linarith
  exact ⟨key _ _ (Real.abs_cos_le_one _) h1, key _ _ (Real.abs_sin_le_one _) h2⟩

/-- The potential error is quadratic in the gauge. -/
lemma chi_bound (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hδ0 : δ (φ t₀) ≤ 1 / 16)
    {t : ℝ} (ht : t₀ ≤ t) : |chi φ φ₁ φ₂ t| ≤ 1000 * (φ₁ t ^ 2 * δ (φ t) ^ 2) := by
  have hgt := (h2.strictMonoOn h1).monotoneOn self_mem_Ici ht ht
  obtain ⟨q1, q2, q3⟩ := qf_bounds h1 h2 hδ0 ht
  have hi := integrable_exp_neg h1 h2 hδ0
  have hk := h2.K_le _ hgt
  have hδ : δ (φ t) ≤ 1 / 16 := (h2.delta_anti self_mem_Ici hgt hgt).trans hδ0
  have ht0 := tail_pos hi (h2.t0_pos.trans_le ht).le
  have a := h2.slope_pos t ht
  have hmm : mm φ t = φ₁ t / qf φ φ₁ t := by
    rw [mm, qf, Real.exp_neg]; change _ = φ₁ t / (φ₁ t * Real.exp (φ t) * tail φ t); field_simp
  set q := qf φ φ₁ t
  set k := K (φ t)
  set d := δ (φ t)
  have hq0 : 0 < q := by linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hk
  have hk2 : k ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; gcongr
  have hk' := abs_le.1 hk
  set e := q - (1 - k) with he
  have e8 : |e| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2]
  have hq : q = 1 - k + e := by rw [he]; ring
  have e1 : chi φ φ₁ φ₂ t = φ₁ t ^ 2 * (((2 * k + 1) * q ^ 2 - 1) / (4 * q ^ 2)) := by
    unfold chi; rw [h2.curv t ht, hmm]; field_simp; ring
  have e2 : (2 * k + 1) * q ^ 2 - 1
      = k ^ 2 * (2 * k - 3) + e * ((1 + 2 * k) * (2 * (1 - k) + e)) := by rw [hq]; ring
  have b1 : |k ^ 2 * (2 * k - 3)| ≤ d ^ 2 * 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
    have : |2 * k - 3| ≤ 4 := by rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2]
    gcongr
  have b2 : |e * ((1 + 2 * k) * (2 * (1 - k) + e))| ≤ 900 * d ^ 2 * (9 / 8 * (19 / 8)) := by
    rw [abs_mul, abs_mul]
    have c1 : |1 + 2 * k| ≤ 9 / 8 := by rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2]
    have c2 : |2 * (1 - k) + e| ≤ 19 / 8 := by
      have := abs_le.1 e8
      rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2]
    gcongr
  have b3 : |(2 * k + 1) * q ^ 2 - 1| ≤ 2409 * d ^ 2 := by
    rw [e2]; refine (abs_add_le _ _).trans ?_; nlinarith [sq_nonneg d]
  rw [e1, abs_mul, abs_of_nonneg (sq_nonneg (φ₁ t)), abs_div, abs_of_pos (by positivity :
    0 < 4 * q ^ 2)]
  have b4 : |(2 * k + 1) * q ^ 2 - 1| / (4 * q ^ 2) ≤ 1000 * d ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (16 / 17 : ℝ) ^ 2 ≤ q ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg d), sq_nonneg d]
  calc _ ≤ φ₁ t ^ 2 * (1000 * d ^ 2) := by gcongr
    _ = _ := by ring

/-- Coefficient of `V_J`. -/
def al (φ φ₁ : ℝ → ℝ) (L : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Real.pi / 2) * (x t * cmp' φ φ₁ bY dY L t - y t * cmp φ bY L t)

/-- Coefficient of `V_Y`. -/
def be (φ φ₁ : ℝ → ℝ) (L : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Real.pi / 2) * (cmp φ bJ L t * y t - cmp' φ φ₁ bJ dJ L t * x t)

section
variable (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0)) {L : ℝ} {x y : ℝ → ℝ}

include hi in
lemma recover (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    x t = al φ φ₁ L x y t * cmp φ bJ L t + be φ φ₁ L x y t * cmp φ bY L t ∧
    y t = al φ φ₁ L x y t * cmp' φ φ₁ bJ dJ L t + be φ φ₁ L x y t * cmp' φ φ₁ bY dY L t := by
  have h := cmp_wronskian (φ₁ := φ₁) hi hL ht.le
  have hp := Real.pi_pos.ne'
  have h' : Real.pi / 2 * (cmp φ bJ L t * cmp' φ φ₁ bY dY L t
      - cmp' φ φ₁ bJ dJ L t * cmp φ bY L t) = -1 := by rw [h]; field_simp
  unfold al be
  constructor
  · linear_combination (x t) * h'
  · linear_combination (y t) * h'

include hi in
lemma hasDerivAt_al (h1 : H1 φ φ₁ φ₂ σ) (hs : Sol φ L x y) (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (al φ φ₁ L x y) (-(Real.pi / 2) * (chi φ φ₁ φ₂ t * cmp φ bY L t * x t)) t := by
  have hU := hasDerivAt_cmp hi h1 (fun z hz => hasDerivAt_bY hz) hL ht
  have hU' := hasDerivAt_cmp' hi h1 (fun z hz => hasDerivAt_bY hz)
    (fun z hz => hasDerivAt_dY hz) hL ht
  have h := (((hs.dx t ht).mul hU').sub ((hs.dy t ht).mul hU)).const_mul (-(Real.pi / 2))
  convert! h using 1
  ring

include hi in
lemma hasDerivAt_be (h1 : H1 φ φ₁ φ₂ σ) (hs : Sol φ L x y) (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (be φ φ₁ L x y) (Real.pi / 2 * (chi φ φ₁ φ₂ t * cmp φ bJ L t * x t)) t := by
  have hU := hasDerivAt_cmp hi h1 (fun z hz => hasDerivAt_bJ hz) hL ht
  have hU' := hasDerivAt_cmp' hi h1 (fun z hz => hasDerivAt_bJ hz)
    (fun z hz => hasDerivAt_dJ hz) hL ht
  have h := ((hU.mul (hs.dy t ht)).sub (hU'.mul (hs.dx t ht))).const_mul (-(Real.pi / 2))
  convert! h using 1
  ring

include hi in
/-- `h ζ^(-1/2) = ω^(-1/2)`. -/
lemma hh_rpow_sq (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    (hh φ t * (L * tail φ t) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / (L * Real.exp (-φ t)) := by
  have htl := tail_pos hi ht
  have hz : 0 < L * tail φ t := by positivity
  rw [mul_pow, hh_sq hi ht, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  norm_num [Real.rpow_neg_one, mm]
  have := Real.exp_ne_zero (-φ t)
  field_simp

include hi in
/-- Transport on an interval on which `ζ ≥ 1/2`. -/
lemma stage (h1 : H1 φ φ₁ φ₂ σ) {C : ℝ} (hC : 0 < C)
    (hCb : ∀ z : ℝ, 1 / 2 ≤ z →
      |bJ z| ≤ C * z ^ (-(1 / 2) : ℝ) ∧ |bY z| ≤ C * z ^ (-(1 / 2) : ℝ))
    (hs : Sol φ L x y) (hL : 0 < L) {r t B : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (hz : ∀ s ∈ Icc r t, 1 / 2 ≤ L * tail φ s) {G G' : ℝ → ℝ}
    (hG : ∀ s ∈ Icc r t, HasDerivAt G (G' s) s)
    (hb : ∀ s ∈ Icc r t, Real.pi / 2 * C ^ 2 * (|chi φ φ₁ φ₂ s| / (L * Real.exp (-φ s))) ≤ G' s)
    (hB : G t - G r ≤ B) :
    |al φ φ₁ L x y t| + |be φ φ₁ L x y t|
      ≤ 2 * Real.exp (2 * B) * (|al φ φ₁ L x y r| + |be φ φ₁ L x y r|) ∧
    |al φ φ₁ L x y t - al φ φ₁ L x y r|
      ≤ 2 * Real.exp (2 * B) * (|al φ φ₁ L x y r| + |be φ φ₁ L x y r|) * (G t - G r) ∧
    |be φ φ₁ L x y t - be φ φ₁ L x y r|
      ≤ 2 * Real.exp (2 * B) * (|al φ φ₁ L x y r| + |be φ φ₁ L x y r|) * (G t - G r) := by
  have hpos : ∀ s ∈ Icc r t, 0 < s := fun s hs' => hr.trans_le hs'.1
  have hp := Real.pi_pos
  have key : ∀ s ∈ Icc r t, ∀ w : ℝ → ℝ, (w = bJ ∨ w = bY) →
      Real.pi / 2 * |chi φ φ₁ φ₂ s * cmp φ w L s * x s|
        ≤ G' s * (|al φ φ₁ L x y s| + |be φ φ₁ L x y s|) := by
    intro s hs' w hw
    have h0 := hh_pos hi (hpos s hs').le
    have hq := hh_rpow_sq hi hL (hpos s hs').le
    obtain ⟨c1, c2⟩ := hCb _ (hz s hs')
    have hz0 : 0 < L * tail φ s := by linarith [hz s hs']
    set ρ := hh φ s * (L * tail φ s) ^ (-(1 / 2) : ℝ) with hρ
    have hρ0 : 0 < ρ := mul_pos h0 (Real.rpow_pos_of_pos hz0 _)
    have d1 : |cmp φ bJ L s| ≤ C * ρ := by
      rw [cmp, abs_mul, abs_of_pos h0, hρ]
      calc _ ≤ hh φ s * (C * (L * tail φ s) ^ (-(1 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
    have d2 : |cmp φ bY L s| ≤ C * ρ := by
      rw [cmp, abs_mul, abs_of_pos h0, hρ]
      calc _ ≤ hh φ s * (C * (L * tail φ s) ^ (-(1 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
    have d3 : |cmp φ w L s| ≤ C * ρ := by rcases hw with rfl | rfl <;> assumption
    have d4 : |x s| ≤ C * ρ * (|al φ φ₁ L x y s| + |be φ φ₁ L x y s|) := by
      rw [(recover (φ₁ := φ₁) (x := x) (y := y) hi hL (hpos s hs')).1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left d1 (abs_nonneg (al φ φ₁ L x y s))
      have := mul_le_mul_of_nonneg_left d2 (abs_nonneg (be φ φ₁ L x y s))
      linarith
    set N := |al φ φ₁ L x y s| + |be φ φ₁ L x y s| with hN
    have hN0 : 0 ≤ N := by positivity
    rw [abs_mul, abs_mul]
    calc _ ≤ Real.pi / 2 * (|chi φ φ₁ φ₂ s| * (C * ρ) * (C * ρ * N)) := by gcongr
      _ = Real.pi / 2 * C ^ 2 * (|chi φ φ₁ φ₂ s| * ρ ^ 2) * N := by ring
      _ = Real.pi / 2 * C ^ 2 * (|chi φ φ₁ φ₂ s| / (L * Real.exp (-φ s))) * N := by
          rw [hq, mul_one_div]
      _ ≤ _ := by gcongr; exact hb s hs'
  have h := transport hrt (fun s hs' => hasDerivAt_al hi h1 hs hL (hpos s hs'))
    (fun s hs' => hasDerivAt_be hi h1 hs hL (hpos s hs')) hG
    (fun s hs' => le_trans (by positivity) (hb s hs'))
    (fun s hs' => by
      have := key s hs' bY (Or.inr rfl)
      rwa [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / 2)])
    (fun s hs' => by
      have := key s hs' bJ (Or.inl rfl)
      rwa [abs_mul (Real.pi / 2), abs_of_pos (by positivity : 0 < Real.pi / 2)]) hB
  exact ⟨h.1 t (right_mem_Icc.2 hrt), h.2⟩

end

/-- A bound near zero extends to a bounded interval. -/
lemma exists_near_bound {f : ℝ → ℝ} {s : ℝ} (hc : ContinuousOn f (Ioi 0))
    (ho : f =O[𝓝[>] 0] fun t => t ^ s) (b : ℝ) :
    ∃ M, 1 ≤ M ∧ ∀ t ∈ Ioc 0 b, |f t| ≤ M * t ^ s := by
  obtain ⟨C, hC⟩ := ho.bound
  obtain ⟨r, hr, hr2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hC
  have hr0 : (0 : ℝ) < r := hr
  have hcq : ContinuousOn (fun t => f t / t ^ s) (Icc r b) := by
    refine ContinuousOn.div (hc.mono fun x hx => hr0.trans_le hx.1) ?_ ?_
    · exact fun x hx => (Real.continuousAt_rpow_const x s
        (Or.inl (hr0.trans_le hx.1).ne')).continuousWithinAt
    · exact fun x hx => (Real.rpow_pos_of_pos (hr0.trans_le hx.1) s).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcq
  refine ⟨max 1 (max C M), le_max_left _ _, fun t ht => ?_⟩
  have hp := Real.rpow_pos_of_pos ht.1 s
  rcases le_total t r with h | h
  · have := hr2 ⟨ht.1, h⟩
    simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hp] at this
    refine this.trans ?_
    gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · have := hM t ⟨h, ht.2⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp] at this
    refine this.trans ?_
    gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

/-- The three bounds of (H1) on a bounded interval. -/
lemma H1.bounds (h1 : H1 φ φ₁ φ₂ σ) (b : ℝ) : ∃ M, 1 ≤ M ∧ ∀ t ∈ Ioc 0 b,
    |φ t| ≤ M * t ^ σ ∧ |φ₁ t| ≤ M * t ^ (σ - 1) ∧ |φ₂ t| ≤ M * t ^ (σ - 2) := by
  have c1 : ContinuousOn φ₁ (Ioi 0) := fun t ht => (h1.deriv2 t ht).continuousAt.continuousWithinAt
  obtain ⟨M0, hM0, b0⟩ := exists_near_bound (h1.cont.mono Ioi_subset_Ici_self) h1.bigO b
  obtain ⟨M1, hM1, b1⟩ := exists_near_bound (continuousOn_id.mul c1) h1.bigO1 b
  obtain ⟨M2, hM2, b2⟩ := exists_near_bound ((continuousOn_id.pow 2).mul h1.cont2) h1.bigO2 b
  refine ⟨M0 + M1 + M2, by linarith, fun t ht => ?_⟩
  have ht0 := ht.1
  have p0 := Real.rpow_pos_of_pos ht0 σ
  have p1 := Real.rpow_pos_of_pos ht0 (σ - 1)
  have p2 := Real.rpow_pos_of_pos ht0 (σ - 2)
  have e1 : t ^ σ = t * t ^ (σ - 1) := by
    rw [Real.rpow_sub_one ht0.ne']; field_simp
  have e2 : t ^ σ = t ^ 2 * t ^ (σ - 2) := by
    rw [Real.rpow_sub ht0, Real.rpow_two]; field_simp
  refine ⟨(b0 t ht).trans (by gcongr; linarith), ?_, ?_⟩
  · have h := b1 t ht
    rw [e1] at h
    simp only [Pi.mul_apply, id, abs_mul, abs_of_pos ht0] at h
    have : |φ₁ t| ≤ M1 * t ^ (σ - 1) := le_of_mul_le_mul_left (by linarith) ht0
    exact this.trans (by gcongr; linarith)
  · have h := b2 t ht
    rw [e2] at h
    simp only [Pi.mul_apply, Pi.pow_apply, id, abs_mul, abs_of_pos (pow_pos ht0 2)] at h
    have : |φ₂ t| ≤ M2 * t ^ (σ - 2) := le_of_mul_le_mul_left (by linarith) (pow_pos ht0 2)
    exact this.trans (by gcongr; linarith)

end SofteningSpring
