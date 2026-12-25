module

public import SofteningSpring.Middle

@[expose] public section

/-! # The two stages of the transport, `1/λ → t₀ → T` -/

open Set Filter Topology MeasureTheory
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

lemma tail_anti (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : tail φ t ≤ tail φ s :=
  setIntegral_mono_set (hi.mono_set (Ioi_subset_Ioi hs))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (ae_of_all _ (Ioi_subset_Ioi hst))

lemma mm_le (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0)) {s t P : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hP : |φ s| ≤ P) : mm φ s ≤ Real.exp P / tail φ t := by
  have := tail_pos hi (hs.trans hst)
  have h2 := tail_anti hi hs hst
  have : -φ s ≤ P := by linarith [(abs_le.1 hP).1]
  unfold mm
  gcongr

set_option maxHeartbeats 800000 in
/-- First stage: from `1/λ` to `t₀`. -/
lemma stage_one (h1 : H1 φ φ₁ φ₂ σ) (hσ : σ < 1)
    (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0)) (ht₀ : 0 < t₀) :
    ∃ R L₀, 0 < R ∧ 1 ≤ L₀ ∧ 1 / L₀ ≤ t₀ ∧ ∀ L ≥ L₀, ∀ x y, Sol φ L x y →
      |al φ φ₁ L x y t₀| + |be φ φ₁ L x y t₀|
        ≤ R * (|al φ φ₁ L x y (1 / L)| + |be φ φ₁ L x y (1 / L)|) ∧
      |al φ φ₁ L x y t₀ - al φ φ₁ L x y (1 / L)|
        ≤ R * L ^ (-σ) * (|al φ φ₁ L x y (1 / L)| + |be φ φ₁ L x y (1 / L)|) ∧
      |be φ φ₁ L x y t₀ - be φ φ₁ L x y (1 / L)|
        ≤ R * L ^ (-σ) * (|al φ φ₁ L x y (1 / L)| + |be φ φ₁ L x y (1 / L)|) := by
  obtain ⟨C, hC, hCb⟩ := exists_cyl_bound
  obtain ⟨M, hM1, hM⟩ := h1.bounds t₀
  have hσ0 := h1.sigma_pos
  have hp := Real.pi_pos
  have htail := tail_pos hi ht₀.le
  set P := M * t₀ ^ σ with hP
  have hP0 : 0 < P := by positivity
  set m0 := Real.exp P / tail φ t₀ with hm0
  have hm00 : 0 < m0 := by positivity
  set Q := M + M ^ 2 * t₀ ^ σ + m0 ^ 2 * t₀ ^ (2 - σ) with hQ
  have hQ0 : 0 < Q := by positivity
  set A := Real.pi / 2 * C ^ 2 * (Q * Real.exp P) with hA
  have hA0 : 0 < A := by positivity
  set R := A / (1 - σ) with hR
  have h1σ : 0 < 1 - σ := by linarith
  have hR0 : 0 < R := by positivity
  refine ⟨2 * Real.exp (2 * R) * (1 + R), max 1 (max (1 / t₀) (1 / (2 * tail φ t₀))),
    by positivity, le_max_left _ _, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have : 1 / t₀ ≤ max 1 (max (1 / t₀) (1 / (2 * tail φ t₀))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ ht₀] at this; linarith
  intro L hL x y hs
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 1 / t₀ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : 1 / (2 * tail φ t₀) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hτ0 : 0 < 1 / L := by positivity
  have hτ : 1 / L ≤ t₀ := by
    rw [div_le_iff₀ hL0]; rw [div_le_iff₀ ht₀] at hL2; linarith
  have hzt : 1 / 2 ≤ L * tail φ t₀ := by
    rw [div_le_iff₀ (by positivity)] at hL3; linarith
  have hchi : ∀ s ∈ Icc (1 / L) t₀, |chi φ φ₁ φ₂ s| ≤ Q * s ^ (σ - 2) ∧ |φ s| ≤ P := by
    intro s hs'
    have hs0 : 0 < s := hτ0.trans_le hs'.1
    obtain ⟨b0, b1, b2⟩ := hM s ⟨hs0, hs'.2⟩
    have hφ : |φ s| ≤ P := b0.trans (by have := hs'.2; rw [hP]; gcongr)
    refine ⟨?_, hφ⟩
    have hmm := mm_le hi hs0.le hs'.2 hφ
    have hmp := mm_pos hi hs0.le
    have p2 := Real.rpow_pos_of_pos hs0 (σ - 2)
    have e1 : (s ^ (σ - 1)) ^ 2 = s ^ σ * s ^ (σ - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      congr 1; push_cast; ring
    have e2 : s ^ (2 - σ) * s ^ (σ - 2) = 1 := by
      rw [← Real.rpow_add hs0]; simp
    have f1 : φ₁ s ^ 2 ≤ M ^ 2 * t₀ ^ σ * s ^ (σ - 2) := by
      calc φ₁ s ^ 2 = |φ₁ s| ^ 2 := (sq_abs _).symm
        _ ≤ (M * s ^ (σ - 1)) ^ 2 := by gcongr
        _ = M ^ 2 * (s ^ σ * s ^ (σ - 2)) := by rw [mul_pow, e1]
        _ ≤ M ^ 2 * (t₀ ^ σ * s ^ (σ - 2)) := by have := hs'.2; gcongr
        _ = _ := by ring
    have f2 : mm φ s ^ 2 ≤ m0 ^ 2 * t₀ ^ (2 - σ) * s ^ (σ - 2) := by
      calc mm φ s ^ 2 ≤ m0 ^ 2 * 1 := by rw [mul_one]; gcongr
        _ = m0 ^ 2 * (s ^ (2 - σ) * s ^ (σ - 2)) := by rw [e2]
        _ ≤ m0 ^ 2 * (t₀ ^ (2 - σ) * s ^ (σ - 2)) := by
            have := hs'.2
            have : 0 ≤ 2 - σ := by linarith
            gcongr
        _ = _ := by ring
    have hb2 := abs_le.1 b2
    have n1 := sq_nonneg (φ₁ s)
    have n2 := sq_nonneg (mm φ s)
    have eQ : Q * s ^ (σ - 2) = M * s ^ (σ - 2) + M ^ 2 * t₀ ^ σ * s ^ (σ - 2)
        + m0 ^ 2 * t₀ ^ (2 - σ) * s ^ (σ - 2) := by rw [hQ]; ring
    unfold chi
    rw [eQ, abs_le]
    constructor <;> linarith [hb2.1, hb2.2]
  have hrp : ∀ s ∈ Icc (1 / L) t₀, HasDerivAt (fun s => -(R / L) * s ^ (σ - 1))
      (A / L * s ^ (σ - 2)) s := by
    intro s hs'
    have hs0 : 0 < s := hτ0.trans_le hs'.1
    have h := (Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl hs0.ne')).const_mul (-(R / L))
    convert! h using 1
    rw [show σ - 1 - 1 = σ - 2 by ring, hR]
    field_simp; ring
  have hLσ : (1 / L) ^ (σ - 1) = L * L ^ (-σ) := by
    rw [one_div, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, neg_sub, sub_eq_add_neg,
      Real.rpow_add hL0, Real.rpow_one]
  have hLs1 : L ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLs0 := Real.rpow_pos_of_pos hL0 (-σ)
  have hΔ : -(R / L) * t₀ ^ (σ - 1) - -(R / L) * (1 / L) ^ (σ - 1) ≤ R * L ^ (-σ) := by
    rw [hLσ]
    have : 0 ≤ R / L * t₀ ^ (σ - 1) := by positivity
    have e : -(R / L) * (L * L ^ (-σ)) = -(R * L ^ (-σ)) := by field_simp
    rw [e]; linarith
  obtain ⟨g1, g2, g3⟩ := stage hi h1 hC hCb hs hL0 (B := R) hτ0 hτ
    (fun s hs' => hzt.trans (by
      have := tail_anti hi (hτ0.trans_le hs'.1).le hs'.2; gcongr)) hrp
    (fun s hs' => by
      obtain ⟨c1, c2⟩ := hchi s hs'
      have hs0 : 0 < s := hτ0.trans_le hs'.1
      have e3 : Real.exp (-P) ≤ Real.exp (-φ s) :=
        Real.exp_le_exp.2 (by linarith [(abs_le.1 c2).2])
      calc _ ≤ Real.pi / 2 * C ^ 2 * ((Q * s ^ (σ - 2)) / (L * Real.exp (-P))) := by gcongr
        _ = _ := by rw [hA, Real.exp_neg]; field_simp)
    (hΔ.trans (mul_le_of_le_one_right hR0.le hLs1))
  set N := |al φ φ₁ L x y (1 / L)| + |be φ φ₁ L x y (1 / L)| with hN
  have hN0 : 0 ≤ N := by positivity
  have k2 : 2 * Real.exp (2 * R) * N * (-(R / L) * t₀ ^ (σ - 1) - -(R / L) * (1 / L) ^ (σ - 1))
      ≤ 2 * Real.exp (2 * R) * (1 + R) * L ^ (-σ) * N := by
    calc _ ≤ 2 * Real.exp (2 * R) * N * (R * L ^ (-σ)) := by gcongr
      _ ≤ 2 * Real.exp (2 * R) * N * ((1 + R) * L ^ (-σ)) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨g1.trans ?_, g2.trans k2, g3.trans k2⟩
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) hN0

/-- Second stage: from `t₀` to `T`. -/
lemma stage_two (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hg0 : 1 ≤ φ t₀)
    (hδ0 : δ (φ t₀) ≤ 1 / 16) :
    ∃ R, 0 < R ∧ ∀ T ≥ t₀, ∀ x y, Sol φ (φ₁ T * Real.exp (φ T)) x y →
      |al φ φ₁ (φ₁ T * Real.exp (φ T)) x y T - al φ φ₁ (φ₁ T * Real.exp (φ T)) x y t₀|
        ≤ R * δ (φ T) ^ 2 * (|al φ φ₁ (φ₁ T * Real.exp (φ T)) x y t₀|
          + |be φ φ₁ (φ₁ T * Real.exp (φ T)) x y t₀|) ∧
      |be φ φ₁ (φ₁ T * Real.exp (φ T)) x y T - be φ φ₁ (φ₁ T * Real.exp (φ T)) x y t₀|
        ≤ R * δ (φ T) ^ 2 * (|al φ φ₁ (φ₁ T * Real.exp (φ T)) x y t₀|
          + |be φ φ₁ (φ₁ T * Real.exp (φ T)) x y t₀|) := by
  obtain ⟨C, hC, hCb⟩ := exists_cyl_bound
  obtain ⟨C1, hC1, hC1b⟩ := h2.delta_exp hg0 (c := 7 / 32) (by norm_num)
  have hi := integrable_exp_neg h1 h2 hδ0
  have hm := (h2.strictMonoOn h1).monotoneOn
  have hp := Real.pi_pos
  set A := 2000 * (Real.pi / 2 * C ^ 2) * C1 ^ 2 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨2 * Real.exp (2 * A) * A, by positivity, fun T hT x y hs => ?_⟩
  have a := h2.slope_pos T hT
  have hgT := hm self_mem_Ici hT hT
  have hd0 := h2.delta_pos _ hgT
  have hd1 := h2.delta_le _ hgT
  set u := φ T with hu
  set L := φ₁ T * Real.exp u with hL
  have hL0 : 0 < L := by positivity
  have hpos : ∀ s ∈ Icc t₀ T, 0 < s := fun s hs' => h2.t0_pos.trans_le hs'.1
  have hzT : 1 / 2 ≤ L * tail φ T := by
    have : L * tail φ T = qf φ φ₁ T := rfl
    rw [this]; linarith [(qf_bounds h1 h2 hδ0 hT).1]
  have hG : ∀ s ∈ Icc t₀ T, HasDerivAt (fun s => A * δ u ^ 2 * Real.exp (-((u - φ s) / 2)))
      (A * δ u ^ 2 / 2 * (φ₁ s * Real.exp (-((u - φ s) / 2)))) s := by
    intro s hs'
    have h := ((((h1.deriv1 s (hpos s hs')).const_sub u).div_const 2).neg.exp).const_mul
      (A * δ u ^ 2)
    convert! h using 1
    simp only [Pi.neg_apply]; ring
  have hΔ : A * δ u ^ 2 * Real.exp (-((u - φ T) / 2))
      - A * δ u ^ 2 * Real.exp (-((u - φ t₀) / 2)) ≤ A * δ u ^ 2 := by
    have e1 : Real.exp (-((u - φ T) / 2)) = 1 := by rw [← hu]; simp
    have : 0 ≤ A * δ u ^ 2 * Real.exp (-((u - φ t₀) / 2)) := by positivity
    rw [e1]; linarith
  obtain ⟨-, g2, g3⟩ := stage hi h1 hC hCb hs hL0 (B := A) h2.t0_pos hT
    (fun s hs' => hzT.trans (by
      have := tail_anti hi (hpos s hs').le hs'.2; gcongr)) hG
    (fun s hs' => by
      have hc := chi_bound h1 h2 hδ0 hs'.1
      have b := h2.slope_pos s hs'.1
      have hgs := hm self_mem_Ici hs'.1 hs'.1
      have hle : φ s ≤ u := hm hs'.1 hT hs'.2
      have hdl := hC1b (φ s) u hgs hle
      have hds := h2.delta_pos _ hgs
      have hgr := slope_exp_growth h1 h2 hδ0 hs'.1 hs'.2
      set q := u - φ s
      have e1 : δ (φ s) ^ 2 ≤ C1 ^ 2 * Real.exp (7 / 16 * q) * δ u ^ 2 := by
        calc _ ≤ (C1 * Real.exp (7 / 32 * q) * δ u) ^ 2 := by gcongr
          _ = C1 ^ 2 * (Real.exp (7 / 32 * q) * Real.exp (7 / 32 * q)) * δ u ^ 2 := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have e2 : φ₁ s / (L * Real.exp (-φ s)) ≤ Real.exp (-(15 / 16 * q)) := by
        rw [div_le_iff₀ (by positivity)]
        have h3 : φ₁ s * Real.exp (φ s) ≤ L * Real.exp (-(15 / 16 * q)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact hgr
        calc φ₁ s = φ₁ s * Real.exp (φ s) * Real.exp (-φ s) := by
              rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ L * Real.exp (-(15 / 16 * q)) * Real.exp (-φ s) := by gcongr
          _ = _ := by ring
      calc _ ≤ Real.pi / 2 * C ^ 2 * ((1000 * (φ₁ s ^ 2 * δ (φ s) ^ 2))
              / (L * Real.exp (-φ s))) := by gcongr
        _ = 1000 * (Real.pi / 2 * C ^ 2) * (φ₁ s * δ (φ s) ^ 2
              * (φ₁ s / (L * Real.exp (-φ s)))) := by ring
        _ ≤ 1000 * (Real.pi / 2 * C ^ 2) * (φ₁ s * (C1 ^ 2 * Real.exp (7 / 16 * q) * δ u ^ 2)
              * Real.exp (-(15 / 16 * q))) := by gcongr
        _ = A * δ u ^ 2 / 2 * (φ₁ s * (Real.exp (7 / 16 * q) * Real.exp (-(15 / 16 * q)))) := by
              rw [hA]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf)
    (hΔ.trans (mul_le_of_le_one_right hA0.le (pow_le_one₀ hd0.le hd1)))
  set N := |al φ φ₁ L x y t₀| + |be φ φ₁ L x y t₀| with hN
  have hN0 : 0 ≤ N := by positivity
  have k2 : 2 * Real.exp (2 * A) * N * (A * δ u ^ 2 * Real.exp (-((u - φ T) / 2))
      - A * δ u ^ 2 * Real.exp (-((u - φ t₀) / 2))) ≤ 2 * Real.exp (2 * A) * A * δ u ^ 2 * N := by
    calc _ ≤ 2 * Real.exp (2 * A) * N * (A * δ u ^ 2) := by gcongr
      _ = _ := by ring
  exact ⟨g2.trans k2, g3.trans k2⟩

end SofteningSpring
