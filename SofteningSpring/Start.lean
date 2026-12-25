module

public import SofteningSpring.Middle

@[expose] public section

/-! # The initial interval `[0, 1/λ]` -/

open Set Filter Topology MeasureTheory
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ : ℝ → ℝ} {σ t₀ : ℝ}

lemma abs_cos_sub_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ => by rw [norm_neg]; exact Real.abs_sin_le_one x) (mem_univ b) (mem_univ a)
  rwa [one_mul] at h

lemma abs_sin_sub_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (fun x _ => Real.abs_cos_le_one x) (mem_univ b) (mem_univ a)
  rwa [one_mul] at h

/-- Smallness on the initial interval. -/
lemma exists_start (h1 : H1 φ φ₁ φ₂ σ) (ht₀ : 0 < t₀) : ∃ M L₀, 1 ≤ M ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀,
    1 / L ≤ t₀ ∧ M * L ^ (-σ) ≤ 1 / 4 ∧ |φ₁ (1 / L)| ≤ M * (L * L ^ (-σ)) ∧
    ∀ s ∈ Ioc 0 (1 / L), |φ s| ≤ M * L ^ (-σ) := by
  obtain ⟨M, hM1, hM⟩ := h1.bounds t₀
  have hσ := h1.sigma_pos
  have hl : Tendsto (fun L : ℝ => M * L ^ (-σ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hσ).const_mul M
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 (hl.eventually (ge_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨M, max 1 (max (1 / t₀) L1), hM1, le_max_left _ _, fun L hL => ?_⟩
  have a1 : 1 ≤ L := (le_max_left _ _).trans hL
  have a2 : 1 / t₀ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have a3 : L1 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hτ0 : 0 < 1 / L := by positivity
  have hτ : 1 / L ≤ t₀ := by
    rw [div_le_iff₀ hL0]; rw [div_le_iff₀ ht₀] at a2; linarith
  have e1 : (1 / L) ^ σ = L ^ (-σ) := by
    rw [one_div, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le]
  have e2 : (1 / L) ^ (σ - 1) = L * L ^ (-σ) := by
    rw [one_div, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, neg_sub, sub_eq_add_neg,
      Real.rpow_add hL0, Real.rpow_one]
  refine ⟨hτ, hL1 L a3, ?_, fun s hs => ?_⟩
  · rw [← e2]; exact (hM _ ⟨hτ0, hτ⟩).2.1
  · refine (hM s ⟨hs.1, hs.2.trans hτ⟩).1.trans ?_
    rw [← e1]
    have := hs.1.le
    have := hs.2
    gcongr

/-- The motion on `[0, 1/λ]` is a rotation up to a small error. -/
lemma rotation (h1 : H1 φ φ₁ φ₂ σ) (ht₀ : 0 < t₀) : ∃ C L₀, 0 < C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀,
    ∀ x y, Sol φ L x y → ∃ p q, x (1 / L) = p * Real.cos 1 + q * Real.sin 1 ∧
      y (1 / L) / L = -p * Real.sin 1 + q * Real.cos 1 ∧
      |p - x 0| ≤ C * L ^ (-σ) * (|x 0| + |y 0 / L|) ∧
      |q - y 0 / L| ≤ C * L ^ (-σ) * (|x 0| + |y 0 / L|) := by
  obtain ⟨M, L₀, hM1, hL₀, h⟩ := exists_start h1 ht₀
  refine ⟨2 * Real.exp 2 * (4 * M), L₀, by positivity, hL₀, fun L hL x y hs => ?_⟩
  obtain ⟨hτ, hsm, -, hφ⟩ := h L hL
  have hL0 : 0 < L := by linarith
  have hτ0 : 0 < 1 / L := by positivity
  have hε := Real.rpow_pos_of_pos hL0 (-σ)
  set ε := L ^ (-σ)
  set τ := 1 / L with hτd
  set P : ℝ → ℝ := fun t => x t * Real.cos (L * t) - y t / L * Real.sin (L * t) with hP
  set Q : ℝ → ℝ := fun t => x t * Real.sin (L * t) + y t / L * Real.cos (L * t) with hQ
  have trig : ∀ t, Real.sin (L * t) ^ 2 + Real.cos (L * t) ^ 2 = 1 := fun t =>
    Real.sin_sq_add_cos_sq _
  have hx : ∀ t, x t = P t * Real.cos (L * t) + Q t * Real.sin (L * t) := fun t => by
    simp only [hP, hQ]; linear_combination (-x t) * trig t
  have hy : ∀ t, y t / L = -P t * Real.sin (L * t) + Q t * Real.cos (L * t) := fun t => by
    simp only [hP, hQ]; linear_combination (-(y t / L)) * trig t
  have hxb : ∀ t, |x t| ≤ |P t| + |Q t| := fun t => by
    nth_rewrite 1 [hx t]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have dc : ∀ t, HasDerivAt (fun t => Real.cos (L * t)) (-Real.sin (L * t) * L) t := fun t => by
    have := ((hasDerivAt_id t).const_mul L).cos
    simpa using this
  have ds : ∀ t, HasDerivAt (fun t => Real.sin (L * t)) (Real.cos (L * t) * L) t := fun t => by
    have := ((hasDerivAt_id t).const_mul L).sin
    simpa using this
  have dP : ∀ t > 0, HasDerivAt P
      (-(Real.sin (L * t) * (L * (1 - Real.exp (-φ t) ^ 2) * x t))) t := by
    intro t ht
    have h := ((hs.dx t ht).mul (dc t)).sub (((hs.dy t ht).div_const L).mul (ds t))
    convert! h using 1
    field_simp; ring
  have dQ : ∀ t > 0, HasDerivAt Q
      (Real.cos (L * t) * (L * (1 - Real.exp (-φ t) ^ 2) * x t)) t := by
    intro t ht
    have h := ((hs.dx t ht).mul (ds t)).add (((hs.dy t ht).div_const L).mul (dc t))
    convert! h using 1
    field_simp; ring
  have hsmall : ∀ t ∈ Ioc 0 τ, |1 - Real.exp (-φ t) ^ 2| ≤ 4 * M * ε := by
    intro t ht
    have h3 := hφ t ht
    have e : Real.exp (-φ t) ^ 2 = Real.exp (-2 * φ t) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h4 : |(-2 * φ t)| ≤ 2 * (M * ε) := by rw [abs_mul]; norm_num; linarith
    rw [e, abs_sub_comm]
    refine (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
  have main : ∀ r ∈ Ioo 0 τ, |P τ - P r| ≤ 2 * Real.exp 2 * (|P r| + |Q r|) * (4 * M * ε) ∧
      |Q τ - Q r| ≤ 2 * Real.exp 2 * (|P r| + |Q r|) * (4 * M * ε) := by
    intro r hr
    have hb : ∀ s ∈ Icc r τ, ∀ c : ℝ, |c| ≤ 1 →
        |c * (L * (1 - Real.exp (-φ s) ^ 2) * x s)| ≤ 4 * M * ε * L * (|P s| + |Q s|) := by
      intro s hs' c hc
      have h3 := hsmall s ⟨hr.1.trans_le hs'.1, hs'.2⟩
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL0]
      calc _ ≤ 1 * (L * (4 * M * ε) * (|P s| + |Q s|)) := by
            have := hxb s; gcongr
        _ = _ := by ring
    have hLτ : L * τ = 1 := by rw [hτd]; field_simp
    have hd : 4 * M * ε * L * τ - 4 * M * ε * L * r ≤ 4 * M * ε := by
      have : 0 ≤ 4 * M * ε * L * r := by have := hr.1; positivity
      have e : 4 * M * ε * L * τ = 4 * M * ε := by linear_combination (4 * M * ε) * hLτ
      linarith
    have h := transport (B := 1) hr.2.le (fun s hs' => dP s (hr.1.trans_le hs'.1))
      (fun s hs' => dQ s (hr.1.trans_le hs'.1))
      (G := fun t => 4 * M * ε * L * t) (G' := fun _ => 4 * M * ε * L)
      (fun s _ => by simpa using (hasDerivAt_id s).const_mul (4 * M * ε * L))
      (fun s _ => by positivity)
      (fun s hs' => by
        have := hb s hs' (-Real.sin (L * s)) (by rw [abs_neg]; exact Real.abs_sin_le_one _)
        rwa [neg_mul] at this)
      (fun s hs' => hb s hs' _ (Real.abs_cos_le_one _)) (by linarith)
    rw [mul_one] at h
    exact ⟨h.2.1.trans (by gcongr), h.2.2.trans (by gcongr)⟩
  have c0 : Tendsto (fun t : ℝ => L * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => L * t) (𝓝 0) (𝓝 (L * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have cx : Tendsto x (𝓝[>] 0) (𝓝 (x 0)) :=
    (hs.contx 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have cy : Tendsto (fun t => y t / L) (𝓝[>] 0) (𝓝 (y 0 / L)) :=
    ((hs.conty 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).div_const L
  have cc := (Real.continuous_cos.tendsto 0).comp c0
  have cs := (Real.continuous_sin.tendsto 0).comp c0
  rw [Real.cos_zero] at cc
  rw [Real.sin_zero] at cs
  have lP : Tendsto P (𝓝[>] 0) (𝓝 (x 0)) := by
    simpa using (cx.mul cc).sub (cy.mul cs)
  have lQ : Tendsto Q (𝓝[>] 0) (𝓝 (y 0 / L)) := by
    simpa using (cx.mul cs).add (cy.mul cc)
  have lB := (((lP.abs.add lQ.abs).const_mul (2 * Real.exp 2)).mul_const (4 * M * ε))
  have hLτ : L * (1 / L) = 1 := by field_simp
  refine ⟨P τ, Q τ, ?_, ?_, ?_, ?_⟩
  · have := hx τ; rwa [hτd, hLτ] at this
  · have := hy τ; rwa [hτd, hLτ] at this
  · refine (le_of_tendsto_of_tendsto ((lP.const_sub (P τ)).abs) lB ?_).trans (le_of_eq (by ring))
    filter_upwards [Ioo_mem_nhdsGT hτ0] with r hr using (main r hr).1
  · refine (le_of_tendsto_of_tendsto ((lQ.const_sub (Q τ)).abs) lB ?_).trans (le_of_eq (by ring))
    filter_upwards [Ioo_mem_nhdsGT hτ0] with r hr using (main r hr).2

/-- `√(2/π)`. -/
def cS : ℝ := Real.sqrt (2 / Real.pi)

lemma cS_nonneg : 0 ≤ cS := Real.sqrt_nonneg _

lemma cS_le : cS ≤ 1 := by
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  rw [one_pow, div_le_one Real.pi_pos]; linarith [Real.two_le_pi]

set_option maxHeartbeats 1000000 in
/-- The comparison functions at time `1/λ`. -/
lemma start_cyl (h1 : H1 φ φ₁ φ₂ σ) (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0))
    (ht₀ : 0 < t₀) (htl : ∀ s ∈ Ioc 0 t₀, tail φ t₀ ≤ tail φ s) :
    ∃ C L₀, 0 < C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      |Real.sqrt L * cmp φ bJ L (1 / L) - cS * Real.cos (L * tail φ 0 - Real.pi / 4 - 1)|
        ≤ C * L ^ (-σ) ∧
      |Real.sqrt L * cmp φ bY L (1 / L) - cS * Real.sin (L * tail φ 0 - Real.pi / 4 - 1)|
        ≤ C * L ^ (-σ) ∧
      |cmp' φ φ₁ bJ dJ L (1 / L) / Real.sqrt L
        - cS * Real.sin (L * tail φ 0 - Real.pi / 4 - 1)| ≤ C * L ^ (-σ) ∧
      |cmp' φ φ₁ bY dY L (1 / L) / Real.sqrt L
        + cS * Real.cos (L * tail φ 0 - Real.pi / 4 - 1)| ≤ C * L ^ (-σ) := by
  obtain ⟨M, L₀, hM1, hL₀, h⟩ := exists_start h1 ht₀
  obtain ⟨C, hC, hb⟩ := exists_bessel_asymp
  have hT := tail_pos hi ht₀.le
  set κ := tail φ t₀ with hκ
  set C3 := 2 * C / κ + 4 * M with hC3
  have hC30 : 0 < C3 := by positivity
  set m0 := Real.exp 1 / κ with hm0
  have hm00 : 0 < m0 := by positivity
  refine ⟨C3 + (m0 + M) * (1 + C3) + 2 * C3 + 2 * M, L₀, by positivity, hL₀, fun L hL => ?_⟩
  obtain ⟨hτ, hsm, hφ1, hφ⟩ := h L hL
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hL0 : 0 < L := by linarith
  have hτ0 : 0 < 1 / L := by positivity
  have hε := Real.rpow_pos_of_pos hL0 (-σ)
  have hε1 : L ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1
    (by linarith [h1.sigma_pos])
  have hinv : 1 / L ≤ L ^ (-σ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [h1.sigma_le])
  set ε := L ^ (-σ)
  set τ := 1 / L with hτd
  have hLτ : L * τ = 1 := by rw [hτd]; field_simp
  have hS0 := cS_nonneg
  have hS1 := cS_le
  have htτ := tail_pos hi hτ0.le
  have hφτ := hφ τ ⟨hτ0, le_rfl⟩
  set z := L * tail φ τ with hz
  have hz0 : 0 < z := by positivity
  have hzκ : 1 / z ≤ ε / κ := by
    have h3 := htl τ ⟨hτ0, hτ⟩
    calc 1 / z ≤ 1 / (L * κ) := by rw [hz]; gcongr
      _ = τ / κ := by rw [hτd]; field_simp
      _ ≤ _ := by gcongr
  -- the phase
  have hph : |z - (L * tail φ 0 - 1)| ≤ 2 * M * ε := by
    have hcont : ContinuousOn (fun s => Real.exp (-φ s)) (uIcc 0 τ) := by
      rw [uIcc_of_le hτ0.le]; exact (h1.cont.neg.rexp).mono Icc_subset_Ici_self
    have e : z - (L * tail φ 0 - 1) = -(L * ∫ s in (0 : ℝ)..τ, (Real.exp (-φ s) - 1)) := by
      rw [intervalIntegral.integral_sub hcont.intervalIntegrable (by simp), hz,
        tail_eq hi hτ0.le]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      linear_combination -hLτ
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (C := 2 * M * ε) (f := fun s => Real.exp (-φ s) - 1) (fun s hs => by
        rw [uIoc_of_le hτ0.le] at hs
        have h3 := hφ s hs
        rw [← abs_neg] at h3
        exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith))
    rw [sub_zero, abs_of_pos hτ0, Real.norm_eq_abs] at hn
    rw [e, abs_neg, abs_mul, abs_of_pos hL0]
    calc _ ≤ L * (2 * M * ε * τ) := by gcongr
      _ = _ := by linear_combination (2 * M * ε) * hLτ
  -- the amplitude
  set r := Real.sqrt L * (hh φ τ * z ^ (-(1 / 2) : ℝ)) with hr
  have hh0 := hh_pos hi hτ0.le
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = Real.exp (φ τ) := by
    rw [hr, mul_pow, Real.sq_sqrt hL0.le, hz, hh_rpow_sq hi hL0 hτ0.le, Real.exp_neg]
    field_simp
  have hr3 : |r - 1| ≤ 2 * M * ε := by
    have h3 := Real.abs_exp_sub_one_le (x := φ τ) (by linarith)
    rw [← hr2] at h3
    have e : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < r + 1)] at h3
    nlinarith [abs_nonneg (r - 1)]
  have hr4 : r ≤ 2 := by linarith [(abs_le.1 hr3).2]
  have amp : ∀ (w : ℝ → ℝ) (c : ℝ), |c| ≤ 1 →
      |w z - cS * c * z ^ (-(1 / 2) : ℝ)| ≤ C * z ^ (-(3 / 2) : ℝ) → ∀ c', |c - c'| ≤ 2 * M * ε →
      |Real.sqrt L * cmp φ w L τ - cS * c'| ≤ C3 * ε := by
    intro w c hc hw c' hc'
    have e : Real.sqrt L * cmp φ w L τ - cS * c'
        = Real.sqrt L * hh φ τ * (w z - cS * c * z ^ (-(1 / 2) : ℝ)) + cS * c * (r - 1)
          + cS * (c - c') := by
      unfold cmp; rw [hr, ← hz]; ring
    have e2 : z ^ (-(3 / 2) : ℝ) = z ^ (-(1 / 2) : ℝ) * (1 / z) := by
      rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hz0,
        Real.rpow_neg_one, one_div z]
    have b1 : |Real.sqrt L * hh φ τ * (w z - cS * c * z ^ (-(1 / 2) : ℝ))| ≤ 2 * C / κ * ε := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ Real.sqrt L * hh φ τ * (C * z ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = r * (C * (1 / z)) := by rw [e2, hr]; ring
        _ ≤ 2 * (C * (ε / κ)) := by gcongr
        _ = _ := by ring
    have b2 : |cS * c * (r - 1)| ≤ 2 * M * ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg hS0]
      calc _ ≤ 1 * 1 * (2 * M * ε) := by gcongr
        _ = _ := by ring
    have b3 : |cS * (c - c')| ≤ 2 * M * ε := by
      rw [abs_mul, abs_of_nonneg hS0]
      calc _ ≤ 1 * (2 * M * ε) := by gcongr
        _ = _ := one_mul _
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2))
      b3).trans (le_of_eq ?_))
    rw [hC3]; ring
  obtain ⟨a1, a2, a3, a4⟩ := hb z hz0
  set ψ := L * tail φ 0 - Real.pi / 4 - 1 with hψ
  have hcos : |Real.cos (z - Real.pi / 4) - Real.cos ψ| ≤ 2 * M * ε :=
    (abs_cos_sub_le _ _).trans (by
      rw [hψ]; convert! hph using 2; ring)
  have hsin : |Real.sin (z - Real.pi / 4) - Real.sin ψ| ≤ 2 * M * ε :=
    (abs_sin_sub_le _ _).trans (by
      rw [hψ]; convert! hph using 2; ring)
  have A1 := amp bJ _ (Real.abs_cos_le_one _) a1 _ hcos
  have A2 := amp bY _ (Real.abs_sin_le_one _) a2 _ hsin
  have A3 := amp dJ (-Real.sin (z - Real.pi / 4)) (by rw [abs_neg]; exact Real.abs_sin_le_one _)
    (by
      refine le_trans (le_of_eq ?_) a3
      congr 1; unfold cS; ring) (-Real.sin ψ) (by
      rw [← abs_neg]; convert! hsin using 2; ring)
  have A4 := amp dY _ (Real.abs_cos_le_one _) a4 _ hcos
  -- the derivatives
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hsL0 := Real.sqrt_pos.2 hL0
  have hexp : |Real.exp (-φ τ) - 1| ≤ 2 * M * ε := by
    rw [← abs_neg] at hφτ
    exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
  have hexp2 : Real.exp (-φ τ) ≤ 2 := by linarith [(abs_le.1 hexp).2]
  have hmm : |(mm φ τ - φ₁ τ) / (2 * L)| ≤ (m0 + M) * ε := by
    have m1 : mm φ τ ≤ m0 := by
      have h3 := htl τ ⟨hτ0, hτ⟩
      have : -φ τ ≤ 1 := by linarith [(abs_le.1 hφτ).1]
      unfold mm; rw [hm0]; gcongr
    have m2 := mm_pos hi hτ0.le
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * L), div_le_iff₀ (by positivity)]
    calc _ ≤ |mm φ τ| + |φ₁ τ| := abs_sub _ _
      _ ≤ m0 + M * (L * ε) := by rw [abs_of_pos m2]; exact add_le_add m1 hφ1
      _ ≤ m0 * (L * ε) + M * (L * ε) := by
          have : 1 ≤ L * ε := by
            have := mul_le_mul_of_nonneg_left hinv hL0.le
            linarith
          have := le_mul_of_one_le_right hm00.le this
          linarith
      _ ≤ _ := by have : 0 ≤ (m0 + M) * ε * L := by positivity
                  linarith
  have der : ∀ (w w' : ℝ → ℝ) (c c' : ℝ), |c| ≤ 1 → |c'| ≤ 1 →
      |Real.sqrt L * cmp φ w L τ - cS * c| ≤ C3 * ε →
      |Real.sqrt L * cmp φ w' L τ - cS * c'| ≤ C3 * ε →
      |cmp' φ φ₁ w w' L τ / Real.sqrt L - -(cS * c')|
        ≤ (C3 + (m0 + M) * (1 + C3) + 2 * C3 + 2 * M) * ε := by
    intro w w' c c' hc hc' h3 h4
    have e : cmp' φ φ₁ w w' L τ / Real.sqrt L - -(cS * c')
        = -((mm φ τ - φ₁ τ) / (2 * L)) * (Real.sqrt L * cmp φ w L τ)
          - Real.exp (-φ τ) * (Real.sqrt L * cmp φ w' L τ - cS * c')
          - cS * c' * (Real.exp (-φ τ) - 1) := by
      unfold cmp'
      have : (mm φ τ - φ₁ τ) / (2 * L) = (mm φ τ - φ₁ τ) / (2 * Real.sqrt L ^ 2) := by rw [hsL]
      rw [this]
      nth_rewrite 2 [← hsL]
      field_simp; ring
    have b1 : |Real.sqrt L * cmp φ w L τ| ≤ 1 + C3 := by
      have e3 : Real.sqrt L * cmp φ w L τ = (Real.sqrt L * cmp φ w L τ - cS * c) + cS * c := by ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      have : |cS * c| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hS0]; exact (mul_le_mul hS1 hc (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
      have : C3 * ε ≤ C3 * 1 := by gcongr
      linarith
    have b2 : |-((mm φ τ - φ₁ τ) / (2 * L)) * (Real.sqrt L * cmp φ w L τ)|
        ≤ (m0 + M) * ε * (1 + C3) := by
      rw [abs_mul, abs_neg]; gcongr
    have b3 : |Real.exp (-φ τ) * (Real.sqrt L * cmp φ w' L τ - cS * c')| ≤ 2 * (C3 * ε) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; gcongr
    have b4 : |cS * c' * (Real.exp (-φ τ) - 1)| ≤ 2 * M * ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg hS0]
      calc _ ≤ 1 * 1 * (2 * M * ε) := by gcongr
        _ = _ := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b2 b3)) b4).trans ?_)
    linarith [mul_pos hC30 hε]
  have wk : C3 * ε ≤ (C3 + (m0 + M) * (1 + C3) + 2 * C3 + 2 * M) * ε := by
    gcongr
    have : 0 ≤ (m0 + M) * (1 + C3) + 2 * C3 + 2 * M := by positivity
    linarith
  refine ⟨A1.trans wk, A2.trans wk, ?_, ?_⟩
  · have := der bJ dJ _ _ (Real.abs_cos_le_one _)
      (by rw [abs_neg]; exact Real.abs_sin_le_one ψ) A1 A3
    convert! this using 3; ring
  · have := der bY dY _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) A2 A4
    rwa [sub_neg_eq_add] at this

end SofteningSpring
