module

public import SofteningSpring.Stages
public import SofteningSpring.Start
public import SofteningSpring.Match

@[expose] public section

/-! # Assembly of the theorem -/

open Set Filter Topology MeasureTheory Asymptotics
noncomputable section

namespace SofteningSpring

variable {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}

/-- The exponent in (H1) may be decreased. -/
lemma H1.half (h1 : H1 φ φ₁ φ₂ σ) : H1 φ φ₁ φ₂ (σ / 2) := by
  have hσ := h1.sigma_pos
  have ho : (fun t : ℝ => t ^ σ) =O[𝓝[>] 0] fun t => t ^ (σ / 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  exact { h1 with
    sigma_pos := by positivity
    sigma_le := by linarith [h1.sigma_le]
    bigO := h1.bigO.trans ho
    bigO1 := h1.bigO1.trans ho
    bigO2 := h1.bigO2.trans ho }

lemma abs_lin_le {a b c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) : |a * c + b * s| ≤ |a| + |b| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
    (mul_le_of_le_one_right (abs_nonneg _) hs)

/-- The coefficients at time `1/λ`. -/
lemma start_final (h1 : H1 φ φ₁ φ₂ σ) (hi : IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0))
    (ht₀ : 0 < t₀) : ∃ C L₀, 0 < C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ x y, Sol φ L x y →
      |al φ φ₁ L x y (1 / L) - Real.sqrt L * (Real.pi / 2 * cS
        * (x 0 * Real.cos (L * tail φ 0 - Real.pi / 4)
          + y 0 / L * Real.sin (L * tail φ 0 - Real.pi / 4)))|
        ≤ C * Real.sqrt L * L ^ (-σ) * (|x 0| + |y 0 / L|) ∧
      |be φ φ₁ L x y (1 / L) - Real.sqrt L * (Real.pi / 2 * cS
        * (x 0 * Real.sin (L * tail φ 0 - Real.pi / 4)
          - y 0 / L * Real.cos (L * tail φ 0 - Real.pi / 4)))|
        ≤ C * Real.sqrt L * L ^ (-σ) * (|x 0| + |y 0 / L|) := by
  obtain ⟨C1, L1, hC1, hL1, hr⟩ := rotation h1 ht₀
  obtain ⟨C2, L2, hC2, hL2, hc⟩ := start_cyl h1 hi ht₀
    (fun s hs => tail_anti hi hs.1.le hs.2)
  have hp := Real.pi_pos
  refine ⟨Real.pi / 2 * (2 * (1 + 2 * C1) * C2 + 2 * C1), max L1 L2, by positivity,
    le_max_of_le_left hL1, fun L hL x y hs => ?_⟩
  have hLa := (le_max_left L1 L2).trans hL
  have hL1' : 1 ≤ L := hL1.trans hLa
  have hL0 : 0 < L := by linarith
  obtain ⟨p, q, e1, e2, d1, d2⟩ := hr L hLa x y hs
  obtain ⟨g1, g2, g3, g4⟩ := hc L ((le_max_right L1 L2).trans hL)
  have hε := Real.rpow_pos_of_pos hL0 (-σ)
  have hε1 : L ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1'
    (by linarith [h1.sigma_pos])
  set ε := L ^ (-σ)
  set a := x 0
  set b := y 0 / L
  set N := |a| + |b| with hN
  have hN0 : 0 ≤ N := by positivity
  set ϑ := L * tail φ 0 - Real.pi / 4 with hϑ
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hsL0 := Real.sqrt_pos.2 hL0
  set s := Real.sqrt L
  have hS0 := cS_nonneg
  have hS1 := cS_le
  have hpq : |p| + |q| ≤ (1 + 2 * C1) * N := by
    have h3 : |p| ≤ |a| + C1 * ε * N := by
      have := abs_add_le (p - a) a; rw [sub_add_cancel] at this; linarith
    have h4 : |q| ≤ |b| + C1 * ε * N := by
      have := abs_add_le (q - b) b; rw [sub_add_cancel] at this; linarith
    have : C1 * ε * N ≤ C1 * 1 * N := by gcongr
    linarith
  have hx : |x (1 / L)| ≤ (1 + 2 * C1) * N := by
    rw [e1]
    exact (abs_lin_le (Real.abs_cos_le_one 1) (Real.abs_sin_le_one 1)).trans hpq
  have hy : |y (1 / L) / L| ≤ (1 + 2 * C1) * N := by
    rw [e2]
    refine (abs_lin_le (Real.abs_sin_le_one 1) (Real.abs_cos_le_one 1)).trans ?_
    rwa [abs_neg]
  have hyL : y (1 / L) = s * s * (y (1 / L) / L) := by
    rw [← sq, hsL]; field_simp
  have c1 : Real.cos ϑ = Real.cos (ϑ - 1) * Real.cos 1 - Real.sin (ϑ - 1) * Real.sin 1 := by
    rw [← Real.cos_add]; ring_nf
  have c2 : Real.sin ϑ = Real.sin (ϑ - 1) * Real.cos 1 + Real.cos (ϑ - 1) * Real.sin 1 := by
    rw [← Real.sin_add]; ring_nf
  -- generic closing step
  have close : ∀ X₁ Y₁ E₁ E₂ u v : ℝ, |X₁| ≤ (1 + 2 * C1) * N → |Y₁| ≤ (1 + 2 * C1) * N →
      |E₁| ≤ C2 * ε → |E₂| ≤ C2 * ε → |u| ≤ 1 → |v| ≤ 1 →
      |s * (Real.pi / 2 * ((X₁ * E₁ + Y₁ * E₂) + cS * ((p - a) * u + (q - b) * v)))|
        ≤ Real.pi / 2 * (2 * (1 + 2 * C1) * C2 + 2 * C1) * s * ε * N := by
    intro X₁ Y₁ E₁ E₂ u v hX hY h3 h4 hu hv
    rw [abs_mul, abs_of_pos hsL0, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    have k1 : |X₁ * E₁ + Y₁ * E₂| ≤ 2 * ((1 + 2 * C1) * N * (C2 * ε)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add (by gcongr) (by gcongr)
    have k2 : |cS * ((p - a) * u + (q - b) * v)| ≤ 2 * (C1 * ε * N) := by
      rw [abs_mul, abs_of_nonneg hS0]
      calc _ ≤ 1 * (|p - a| + |q - b|) := by gcongr; exact abs_lin_le hu hv
        _ ≤ _ := by linarith
    calc _ ≤ s * (Real.pi / 2 * (2 * ((1 + 2 * C1) * N * (C2 * ε)) + 2 * (C1 * ε * N))) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add k1 k2)
      _ = _ := by ring
  constructor
  · have h := close (-x (1 / L)) (y (1 / L) / L) _ _ (Real.cos ϑ) (Real.sin ϑ)
      (by rwa [abs_neg]) hy g4 g2 (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    refine le_trans (le_of_eq ?_) h
    congr 1
    have ex : al φ φ₁ L x y (1 / L) = s * (Real.pi / 2 * (-x (1 / L) * (cmp' φ φ₁ bY dY L (1 / L) / s)
        + y (1 / L) / L * (s * cmp φ bY L (1 / L)))) := by
      unfold al; nth_rewrite 1 [hyL]; field_simp; ring
    rw [ex, e1, e2, c1, c2]; ring
  · have h := close (x (1 / L)) (-(y (1 / L) / L)) _ _ (Real.sin ϑ) (-Real.cos ϑ)
      hx (by rwa [abs_neg]) g3 g1 (Real.abs_sin_le_one _)
      (by rw [abs_neg]; exact Real.abs_cos_le_one _)
    refine le_trans (le_of_eq ?_) h
    congr 1
    have ex : be φ φ₁ L x y (1 / L) = s * (Real.pi / 2 * (x (1 / L) * (cmp' φ φ₁ bJ dJ L (1 / L) / s)
        + -(y (1 / L) / L) * (s * cmp φ bJ L (1 / L)))) := by
      unfold be; nth_rewrite 1 [hyL]; field_simp; ring
    rw [ex, e1, e2, c1, c2]; ring

/-- The coefficients at time `T`. -/
lemma coeffs_T (h1 : H1 φ φ₁ φ₂ σ) (hσ : σ < 1) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) (hg0 : 1 ≤ φ t₀)
    (hδ0 : δ (φ t₀) ≤ 1 / 16) :
    ∃ C L₀, 0 < C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ t₀, L = φ₁ T * Real.exp (φ T) →
      ∀ x y, Sol φ L x y →
      |al φ φ₁ L x y T - Real.sqrt L * (Real.pi / 2 * cS
        * (x 0 * Real.cos (L * tail φ 0 - Real.pi / 4)
          + y 0 / L * Real.sin (L * tail φ 0 - Real.pi / 4)))|
        ≤ C * Real.sqrt L * δ (φ T) ^ 2 * (|x 0| + |y 0 / L|) ∧
      |be φ φ₁ L x y T - Real.sqrt L * (Real.pi / 2 * cS
        * (x 0 * Real.sin (L * tail φ 0 - Real.pi / 4)
          - y 0 / L * Real.cos (L * tail φ 0 - Real.pi / 4)))|
        ≤ C * Real.sqrt L * δ (φ T) ^ 2 * (|x 0| + |y 0 / L|) := by
  have hi := integrable_exp_neg h1 h2 hδ0
  obtain ⟨C1, L1, hC1, hL1, s1⟩ := start_final h1 hi h2.t0_pos
  obtain ⟨R1, L2, hR1, hL2, -, s2⟩ := stage_one h1 hσ hi h2.t0_pos
  obtain ⟨R2, hR2, s3⟩ := stage_two h1 h2 hg0 hδ0
  obtain ⟨C3, hC3, s4⟩ := exists_small h1 h2 hg0 hδ0 h1.sigma_pos
  have hp := Real.pi_pos
  have hS0 := cS_nonneg
  have hS1 := cS_le
  set W := Real.pi + 2 * C1 with hW
  have hW0 : 0 < W := by positivity
  refine ⟨C1 * C3 + R1 * C3 * W + R2 * R1 * W, max L1 L2, by positivity,
    le_max_of_le_left hL1, fun L hL T hT hLT x y hs => ?_⟩
  have hLa := (le_max_left L1 L2).trans hL
  have hL1' : 1 ≤ L := hL1.trans hLa
  have hL0 : 0 < L := by linarith
  obtain ⟨a1, a2⟩ := s1 L hLa x y hs
  obtain ⟨b0, b1, b2⟩ := s2 L ((le_max_right L1 L2).trans hL) x y hs
  obtain ⟨c1, c2⟩ := s3 T hT x y (hLT ▸ hs)
  rw [← hLT] at c1 c2
  have hsm := s4 T hT
  rw [← hLT] at hsm
  have hε := Real.rpow_pos_of_pos hL0 (-σ)
  have hε1 : L ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1'
    (by linarith [h1.sigma_pos])
  set ε := L ^ (-σ)
  set N := |x 0| + |y 0 / L| with hN
  have hN0 : 0 ≤ N := by positivity
  set ϑ := L * tail φ 0 - Real.pi / 4
  have hsL0 := Real.sqrt_pos.2 hL0
  set s := Real.sqrt L
  set d2 := δ (φ T) ^ 2 with hd2
  have hd20 : 0 ≤ d2 := sq_nonneg _
  set Nτ := |al φ φ₁ L x y (1 / L)| + |be φ φ₁ L x y (1 / L)| with hNτ
  have size : ∀ u v Z e : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      |Z - s * (Real.pi / 2 * cS * (x 0 * u + y 0 / L * v))| ≤ C1 * s * ε * N →
      |Z| ≤ (Real.pi / 2 + C1) * s * N := by
    intro u v Z e hu hv h
    have h5 : |s * (Real.pi / 2 * cS * (x 0 * u + y 0 / L * v))| ≤ s * (Real.pi / 2 * 1 * N) := by
      rw [abs_mul, abs_of_pos hsL0, abs_mul, abs_of_nonneg (by positivity)]
      gcongr; exact abs_lin_le hu hv
    have h6 := abs_add_le (Z - s * (Real.pi / 2 * cS * (x 0 * u + y 0 / L * v)))
      (s * (Real.pi / 2 * cS * (x 0 * u + y 0 / L * v)))
    rw [sub_add_cancel] at h6
    have h7 : C1 * s * ε * N ≤ C1 * s * 1 * N := by gcongr
    linarith
  have n1 := size _ _ _ 0 (Real.abs_cos_le_one ϑ) (Real.abs_sin_le_one ϑ) a1
  have n2 := size (Real.sin ϑ) (-Real.cos ϑ) (be φ φ₁ L x y (1 / L)) 0 (Real.abs_sin_le_one ϑ)
    (by rw [abs_neg]; exact Real.abs_cos_le_one ϑ) (by
      rw [show x 0 * Real.sin ϑ + y 0 / L * -Real.cos ϑ
        = x 0 * Real.sin ϑ - y 0 / L * Real.cos ϑ by ring]; exact a2)
  have hNτb : Nτ ≤ W * s * N := by
    calc Nτ ≤ (Real.pi / 2 + C1) * s * N + (Real.pi / 2 + C1) * s * N := add_le_add n1 n2
      _ = _ := by rw [hW]; ring
  have k1 : C1 * s * ε * N ≤ C1 * C3 * s * d2 * N := by
    calc _ ≤ C1 * s * (C3 * d2) * N := by gcongr
      _ = _ := by ring
  have k2 : R1 * ε * Nτ ≤ R1 * C3 * W * s * d2 * N := by
    calc _ ≤ R1 * (C3 * d2) * (W * s * N) := by gcongr
      _ = _ := by ring
  have k3 : R2 * d2 * (|al φ φ₁ L x y t₀| + |be φ φ₁ L x y t₀|) ≤ R2 * R1 * W * s * d2 * N := by
    calc _ ≤ R2 * d2 * (R1 * (W * s * N)) := by gcongr; exact b0.trans (by gcongr)
      _ = _ := by ring
  have fin : ∀ Z₁ Z₂ Z₃ Z₀ : ℝ, |Z₁ - Z₂| ≤ R2 * d2 * (|al φ φ₁ L x y t₀| + |be φ φ₁ L x y t₀|) →
      |Z₂ - Z₃| ≤ R1 * ε * Nτ → |Z₃ - Z₀| ≤ C1 * s * ε * N →
      |Z₁ - Z₀| ≤ (C1 * C3 + R1 * C3 * W + R2 * R1 * W) * s * d2 * N := by
    intro Z₁ Z₂ Z₃ Z₀ h3 h4 h5
    have e : Z₁ - Z₀ = (Z₁ - Z₂) + (Z₂ - Z₃) + (Z₃ - Z₀) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4))
      h5).trans ?_)
    linarith
  exact ⟨fin _ _ _ _ c1 b1 a1, fin _ _ _ _ c2 b2 a2⟩

/-- Size of the comparison functions at time `T`. -/
lemma cmp_T_bound : ∃ W, 0 < W ∧ ∀ {φ φ₁ φ₂ K δ : ℝ → ℝ} {σ t₀ D : ℝ}
    (_ : H1 φ φ₁ φ₂ σ) (_ : H2 φ φ₁ φ₂ K δ t₀ D) (_ : δ (φ t₀) ≤ 1 / 16) {T : ℝ} (_ : t₀ ≤ T),
    ∀ w w' : ℝ → ℝ, ((w = bJ ∧ w' = dJ) ∨ (w = bY ∧ w' = dY)) →
      φ₁ T * |cmp φ w (φ₁ T * Real.exp (φ T)) T| ≤ W * Real.sqrt (φ₁ T) ∧
      |cmp' φ φ₁ w w' (φ₁ T * Real.exp (φ T)) T| ≤ W * Real.sqrt (φ₁ T) := by
  have hb : ∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) →
      ∃ M, 0 ≤ M ∧ ∀ q ∈ Icc (16 / 17 : ℝ) (16 / 15), |f q| ≤ M := by
    intro f hf
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (16 / 17 : ℝ)) (b := 16 / 15)).exists_bound_of_continuousOn
      (hf.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
    exact ⟨M, (norm_nonneg _).trans (hM 1 (by constructor <;> norm_num)), hM⟩
  obtain ⟨M1, p1, m1⟩ := hb _ cont_bJ
  obtain ⟨M2, p2, m2⟩ := hb _ cont_bY
  obtain ⟨M3, p3, m3⟩ := hb _ cont_dJ
  obtain ⟨M4, p4, m4⟩ := hb _ cont_dY
  set M := M1 + M2 + M3 + M4 with hM
  refine ⟨4 * M + 1, by positivity, ?_⟩
  intro φ φ₁ φ₂ K δ σ t₀ D h1 h2 hδ0 T hT w w' hw
  obtain ⟨q1, q2, -⟩ := qf_bounds h1 h2 hδ0 hT
  have hi := integrable_exp_neg h1 h2 hδ0
  have hT0 := h2.t0_pos.trans_le hT
  have a := h2.slope_pos T hT
  have hz : φ₁ T * Real.exp (φ T) * tail φ T = qf φ φ₁ T := rfl
  have ht := tail_pos hi hT0.le
  set q := qf φ φ₁ T with hq
  have hq0 : 0 < q := by linarith
  have hmm : mm φ T = φ₁ T / q := by
    rw [← hz, mm, Real.exp_neg]; field_simp
  have he : φ₁ T * Real.exp (φ T) * Real.exp (-φ T) = φ₁ T := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have bw : |w q| ≤ M ∧ |w' q| ≤ M := by
    have i1 := m1 q ⟨q1, q2⟩
    have i2 := m2 q ⟨q1, q2⟩
    have i3 := m3 q ⟨q1, q2⟩
    have i4 := m4 q ⟨q1, q2⟩
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have hM0 : 0 ≤ M := by positivity
  have hsd : Real.sqrt (φ₁ T) ^ 2 = φ₁ T := Real.sq_sqrt a.le
  have hsd0 := Real.sqrt_pos.2 a
  have hh0 := hh_pos hi hT0.le
  have hhs : φ₁ T * hh φ T ≤ 2 * Real.sqrt (φ₁ T) := by
    have h := hh_sq hi hT0.le
    rw [hmm] at h
    have e : (φ₁ T * hh φ T) ^ 2 ≤ (2 * Real.sqrt (φ₁ T)) ^ 2 := by
      rw [mul_pow, h, mul_pow, hsd]
      have : φ₁ T ^ 2 * (1 / (φ₁ T / q)) = φ₁ T * q := by field_simp
      rw [this]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 e
  have key : ∀ f : ℝ → ℝ, |f q| ≤ M →
      φ₁ T * |cmp φ f (φ₁ T * Real.exp (φ T)) T| ≤ 2 * M * Real.sqrt (φ₁ T) := by
    intro f hf
    rw [cmp, hz, abs_mul, abs_of_pos hh0]
    calc _ = φ₁ T * hh φ T * |f q| := by ring
      _ ≤ 2 * Real.sqrt (φ₁ T) * M := by gcongr
      _ = _ := by ring
  have k1 := key w bw.1
  have k2 := key w' bw.2
  refine ⟨k1.trans (by gcongr; linarith), ?_⟩
  unfold cmp'
  rw [he, hmm]
  have e : -(φ₁ T / q - φ₁ T) / 2 * cmp φ w (φ₁ T * Real.exp (φ T)) T
      = -((1 / q - 1) / 2) * (φ₁ T * cmp φ w (φ₁ T * Real.exp (φ T)) T) := by ring
  have hq' : |-((1 / q - 1) / 2)| ≤ 1 := by
    have u1 : 1 / q ≤ 17 / 16 := by rw [div_le_iff₀ hq0]; linarith
    have u2 : 0 < 1 / q := by positivity
    rw [abs_le]; constructor <;> linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (φ₁ T), abs_of_pos a, abs_mul (φ₁ T), abs_of_pos a]
  have := mul_le_mul hq' k1 (by positivity) zero_le_one
  nlinarith

/-- The rotation by `πκ/4`. -/
lemma phase_shift {A k d a b ϑ : ℝ} (hk : |k| ≤ d) (hd : d ≤ 1 / 16) :
    |(1 + A * k) * (b * Real.cos (ϑ + Real.pi * k / 4) - a * Real.sin (ϑ + Real.pi * k / 4))
      - ((1 + A * k) * (b * Real.cos ϑ - a * Real.sin ϑ)
        - Real.pi * k / 4 * (a * Real.cos ϑ + b * Real.sin ϑ))|
      ≤ (3 + 3 * |A|) * d ^ 2 * (|a| + |b|) := by
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hk
  set h := Real.pi * k / 4 with hh
  have hhk : |h| ≤ d := by
    rw [hh, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (four_pos (α := ℝ))]
    have : Real.pi * |k| ≤ 4 * |k| := by gcongr
    linarith
  have h1 : |h| ≤ 1 := by linarith
  have hh2 : h ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; gcongr
  have c1 : |Real.cos h - 1| ≤ d ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one h])]
    linarith [Real.one_sub_sq_div_two_le_cos (x := h), sq_nonneg h]
  have c2 : |Real.sin h - h| ≤ d ^ 2 := by
    refine (Real.abs_sin_sub_le_abs_sin_pow_three h1).trans ?_
    have h3 : |Real.sin h| ≤ |h| := Real.abs_sin_le_abs
    calc |Real.sin h| ^ 3 ≤ |h| ^ 3 := by gcongr
      _ = |h| ^ 2 * |h| := by ring
      _ ≤ d ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  set X := a * Real.cos ϑ + b * Real.sin ϑ with hX
  set Y := b * Real.cos ϑ - a * Real.sin ϑ with hY
  have bX : |X| ≤ |a| + |b| := abs_lin_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  have bY' : |Y| ≤ |a| + |b| := by
    have := abs_lin_le (a := b) (b := -a) (Real.abs_cos_le_one ϑ) (Real.abs_sin_le_one ϑ)
    rw [abs_neg] at this
    rw [hY, show b * Real.cos ϑ - a * Real.sin ϑ = b * Real.cos ϑ + -a * Real.sin ϑ by ring]
    linarith
  have hAk : |1 + A * k| ≤ 1 + |A| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    have : |A| * |k| ≤ |A| * 1 := by gcongr; linarith
    linarith
  have e : (1 + A * k) * (b * Real.cos (ϑ + h) - a * Real.sin (ϑ + h)) - ((1 + A * k) * Y - h * X)
      = (1 + A * k) * (Y * (Real.cos h - 1)) - (1 + A * k) * (X * (Real.sin h - h))
        - A * (k * h * X) := by
    rw [Real.cos_add, Real.sin_add, hX, hY]; ring
  rw [e]
  set N := |a| + |b| with hN
  have hN0 : 0 ≤ N := by positivity
  have t1 : |(1 + A * k) * (Y * (Real.cos h - 1))| ≤ (1 + |A|) * (N * d ^ 2) := by
    rw [abs_mul, abs_mul]; gcongr
  have t2 : |(1 + A * k) * (X * (Real.sin h - h))| ≤ (1 + |A|) * (N * d ^ 2) := by
    rw [abs_mul, abs_mul]; gcongr
  have t3 : |A * (k * h * X)| ≤ |A| * (d * d * N) := by
    rw [abs_mul, abs_mul, abs_mul]; gcongr
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  nlinarith [mul_nonneg hN0 (sq_nonneg d), abs_nonneg A]

/-- The main theorem under normalised hypotheses. -/
lemma main_normalized (h1 : H1 φ φ₁ φ₂ σ) (hσ : σ < 1) (h2 : H2 φ φ₁ φ₂ K δ t₀ D)
    (hg0 : 1 ≤ φ t₀) (hδ0 : δ (φ t₀) ≤ 1 / 16) :
    ∃ C L₀, 0 < C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ t₀, L = φ₁ T * Real.exp (φ T) →
      ∀ x y, Sol φ L x y → ∃ v, Tendsto y atTop (𝓝 v) ∧
        |v - Real.sqrt (2 * L * φ₁ T / Real.pi) * ((1 + cA * K (φ T))
          * (y 0 / L * Real.cos (L * tail φ 0 - Real.pi / 4 + Real.pi * K (φ T) / 4)
            - x 0 * Real.sin (L * tail φ 0 - Real.pi / 4 + Real.pi * K (φ T) / 4)))|
          ≤ C * Real.sqrt (2 * L * φ₁ T / Real.pi) * δ (φ T) ^ 2 * (|x 0| + |y 0 / L|) := by
  obtain ⟨C1, L₀, hC1, hL₀, s1⟩ := coeffs_T h1 hσ h2 hg0 hδ0
  obtain ⟨C2, hC2, s2⟩ := layer_velocity
  obtain ⟨W, hW, s3⟩ := cmp_T_bound
  obtain ⟨⟨C3, hC3, m1⟩, ⟨C4, hC4, m2⟩⟩ := match_coeffs
  have hp := Real.pi_pos
  have hS0 := cS_nonneg
  have hS1 := cS_le
  have hSp : 0 < cS := Real.sqrt_pos.2 (by positivity)
  set B := 1 + C3 + C4 + 2 / Real.pi * (1 + |cA|) with hB
  have hB0 : 0 < B := by positivity
  set E := 2 * C1 * B + Real.pi / 2 * (C3 + C4) + 4 * W * C2 * (Real.pi / 2 + C1) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨E / cS + (3 + 3 * |cA|), L₀, by positivity, hL₀, fun L hL T hT hLT x y hs => ?_⟩
  have hL0 : 0 < L := by linarith
  have a := h2.slope_pos T hT
  obtain ⟨hMS, wJ⟩ := wr_eq h1 h2 hδ0 hT bJ dJ
  obtain ⟨-, wY⟩ := wr_eq h1 h2 hδ0 hT bY dY
  obtain ⟨c1, c2⟩ := s3 h1 h2 hδ0 hT bJ dJ (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨c3, c4⟩ := s3 h1 h2 hδ0 hT bY dY (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨v, hv, hvb⟩ := s2 h1 h2 hδ0 hT (hLT ▸ hs)
  obtain ⟨a1, a2⟩ := s1 L hL T hT hLT x y hs
  have hi := integrable_exp_neg h1 h2 hδ0
  obtain ⟨rx, ry⟩ := recover (φ₁ := φ₁) (x := x) (y := y) hi hL0 (h2.t0_pos.trans_le hT)
  rw [← hLT] at wJ wY c1 c2 c3 c4
  have f1 := m1 _ hMS
  have f2 := m2 _ hMS
  obtain ⟨hk, hd, -⟩ := id hMS
  simp only at f1 f2 hk hd
  refine ⟨v, hv, ?_⟩
  set rJ := wr bJ dJ (qf φ φ₁ T, K (φ T), δ (φ T))
  set rY := wr bY dY (qf φ φ₁ T, K (φ T), δ (φ T))
  set k := K (φ T)
  set d := δ (φ T)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hk
  have hd1 : d ^ 2 ≤ 1 := by nlinarith
  have hk1 : |k| ≤ 1 := by linarith
  set ϑ := L * tail φ 0 - Real.pi / 4 with hϑ
  set N := |x 0| + |y 0 / L| with hN
  have hN0 : 0 ≤ N := by positivity
  set aT := al φ φ₁ L x y T
  set bT := be φ φ₁ L x y T
  have hsL0 := Real.sqrt_pos.2 hL0
  have hsd0 := Real.sqrt_pos.2 a
  have hsq : Real.sqrt (2 * L * φ₁ T / Real.pi) = cS * (Real.sqrt L * Real.sqrt (φ₁ T)) := by
    rw [cS, ← Real.sqrt_mul hL0.le, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [hsq]
  set s := Real.sqrt L
  set r := Real.sqrt (φ₁ T)
  set X := x 0 * Real.cos ϑ + y 0 / L * Real.sin ϑ with hX
  set Y := y 0 / L * Real.cos ϑ - x 0 * Real.sin ϑ with hY
  have bX : |X| ≤ N := abs_lin_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  have bYY : |Y| ≤ N := by
    have := abs_lin_le (a := y 0 / L) (b := -x 0) (Real.abs_cos_le_one ϑ) (Real.abs_sin_le_one ϑ)
    rw [abs_neg] at this
    rw [hY, show y 0 / L * Real.cos ϑ - x 0 * Real.sin ϑ
      = y 0 / L * Real.cos ϑ + -x 0 * Real.sin ϑ by ring]
    linarith
  have a2' : |bT - -(s * (Real.pi / 2 * cS * Y))| ≤ C1 * s * d ^ 2 * N := by
    refine le_trans (le_of_eq ?_) a2
    congr 1; rw [hY]; ring
  -- the Wronskian in terms of the coefficients
  have hW0 : y T * (bJ 1 + k * g1 1) + φ₁ T * x T * (dJ 1 + k * dg1 1)
      = r * (aT * rJ + bT * rY) := by
    rw [rx, ry]; linear_combination aT * wJ + bT * wY
  rw [hW0] at hvb
  -- sizes
  have sz : ∀ Z Z₀ : ℝ, |Z₀| ≤ N → (|Z - s * (Real.pi / 2 * cS * Z₀)| ≤ C1 * s * d ^ 2 * N) →
      |Z| ≤ (Real.pi / 2 + C1) * s * N := by
    intro Z Z₀ h3 h4
    have h5 : |s * (Real.pi / 2 * cS * Z₀)| ≤ s * (Real.pi / 2 * 1 * N) := by
      rw [abs_mul, abs_of_pos hsL0, abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have h6 := abs_add_le (Z - s * (Real.pi / 2 * cS * Z₀)) (s * (Real.pi / 2 * cS * Z₀))
    rw [sub_add_cancel] at h6
    have h7 : C1 * s * d ^ 2 * N ≤ C1 * s * 1 * N := by gcongr
    linarith
  have na := sz aT X bX a1
  have nb := sz bT (-Y) (by rwa [abs_neg]) (by
    refine le_trans (le_of_eq ?_) a2'
    congr 1; ring)
  have hxy : φ₁ T * |x T| + |y T| ≤ 4 * W * r * ((Real.pi / 2 + C1) * s * N) := by
    have h3 : φ₁ T * |x T| ≤ |aT| * (W * r) + |bT| * (W * r) := by
      rw [rx]
      calc _ ≤ φ₁ T * (|aT| * |cmp φ bJ L T| + |bT| * |cmp φ bY L T|) := by
            rw [← abs_mul, ← abs_mul]; gcongr; exact abs_add_le _ _
        _ = |aT| * (φ₁ T * |cmp φ bJ L T|) + |bT| * (φ₁ T * |cmp φ bY L T|) := by ring
        _ ≤ _ := by gcongr
    have h4 : |y T| ≤ |aT| * (W * r) + |bT| * (W * r) := by
      rw [ry]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    have h5 : |aT| * (W * r) ≤ (Real.pi / 2 + C1) * s * N * (W * r) := by gcongr
    have h6 : |bT| * (W * r) ≤ (Real.pi / 2 + C1) * s * N * (W * r) := by gcongr
    linarith
  have hvb' : |v - r * (aT * rJ + bT * rY)|
      ≤ 4 * W * C2 * (Real.pi / 2 + C1) * (s * r * d ^ 2 * N) := by
    refine hvb.trans ?_
    calc _ ≤ C2 * d ^ 2 * (4 * W * r * ((Real.pi / 2 + C1) * s * N)) := by gcongr
      _ = _ := by ring
  -- the leading part
  have f1' : |rJ - -(k / 2)| ≤ C3 * d ^ 2 := by
    refine le_trans (le_of_eq ?_) f1; congr 1; ring
  have f2' : |rY - -(2 / Real.pi * (1 + cA * k))| ≤ C4 * d ^ 2 := by
    refine le_trans (le_of_eq ?_) f2; congr 1; ring
  have hrJ : |rJ| ≤ B := by
    have h3 := abs_add_le (rJ - -(k / 2)) (-(k / 2))
    rw [sub_add_cancel, abs_neg, abs_div, abs_of_pos (two_pos (α := ℝ))] at h3
    have h4 : C3 * d ^ 2 ≤ C3 * 1 := by gcongr
    have : 0 ≤ 2 / Real.pi * (1 + |cA|) := by positivity
    linarith
  have hrY : |rY| ≤ B := by
    have h3 := abs_add_le (rY - -(2 / Real.pi * (1 + cA * k))) (-(2 / Real.pi * (1 + cA * k)))
    rw [sub_add_cancel, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)] at h3
    have h4 : C4 * d ^ 2 ≤ C4 * 1 := by gcongr
    have h5 : |1 + cA * k| ≤ 1 + |cA| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul]
      have : |cA| * |k| ≤ |cA| * 1 := by gcongr
      linarith
    have h6 : 2 / Real.pi * |1 + cA * k| ≤ 2 / Real.pi * (1 + |cA|) := by gcongr
    linarith
  have lead : |r * (aT * rJ + bT * rY)
      - cS * (s * r) * ((1 + cA * k) * Y - Real.pi * k / 4 * X)|
      ≤ (2 * C1 * B + Real.pi / 2 * (C3 + C4)) * (s * r * d ^ 2 * N) := by
    have e : r * (aT * rJ + bT * rY) - cS * (s * r) * ((1 + cA * k) * Y - Real.pi * k / 4 * X)
        = r * ((aT - s * (Real.pi / 2 * cS * X)) * rJ
            + (bT - -(s * (Real.pi / 2 * cS * Y))) * rY
          + (s * (Real.pi / 2 * cS * X) * (rJ - -(k / 2))
            + -(s * (Real.pi / 2 * cS * Y)) * (rY - -(2 / Real.pi * (1 + cA * k))))) := by
      field_simp; ring
    have q : ∀ Z : ℝ, |Z| ≤ N → |s * (Real.pi / 2 * cS * Z)| ≤ s * (Real.pi / 2 * 1 * N) := by
      intro Z hZ
      rw [abs_mul, abs_of_pos hsL0, abs_mul, abs_of_nonneg (by positivity)]; gcongr
    rw [e, abs_mul, abs_of_pos hsd0]
    have g1' : |(aT - s * (Real.pi / 2 * cS * X)) * rJ| ≤ C1 * s * d ^ 2 * N * B := by
      rw [abs_mul]; gcongr
    have g2' : |(bT - -(s * (Real.pi / 2 * cS * Y))) * rY| ≤ C1 * s * d ^ 2 * N * B := by
      rw [abs_mul]; gcongr
    have g3' : |s * (Real.pi / 2 * cS * X) * (rJ - -(k / 2))|
        ≤ s * (Real.pi / 2 * 1 * N) * (C3 * d ^ 2) := by
      rw [abs_mul]; have := q X bX; gcongr
    have g4' : |-(s * (Real.pi / 2 * cS * Y)) * (rY - -(2 / Real.pi * (1 + cA * k)))|
        ≤ s * (Real.pi / 2 * 1 * N) * (C4 * d ^ 2) := by
      rw [abs_mul, abs_neg]; have := q Y bYY; gcongr
    calc _ ≤ r * ((C1 * s * d ^ 2 * N * B + C1 * s * d ^ 2 * N * B)
          + (s * (Real.pi / 2 * 1 * N) * (C3 * d ^ 2) + s * (Real.pi / 2 * 1 * N) * (C4 * d ^ 2))) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add g1' g2'))
            ((abs_add_le _ _).trans (add_le_add g3' g4')))
      _ = _ := by ring
  have ps := phase_shift (A := cA) (a := x 0) (b := y 0 / L) (ϑ := ϑ) hk hd
  set Z := (1 + cA * k) * (y 0 / L * Real.cos (ϑ + Real.pi * k / 4)
    - x 0 * Real.sin (ϑ + Real.pi * k / 4))
  set Z' := (1 + cA * k) * Y - Real.pi * k / 4 * X with hZ'
  have e : v - cS * (s * r) * Z = (v - r * (aT * rJ + bT * rY))
      + (r * (aT * rJ + bT * rY) - cS * (s * r) * Z') + -(cS * (s * r) * (Z - Z')) := by ring
  have last : |-(cS * (s * r) * (Z - Z'))| ≤ cS * (s * r) * ((3 + 3 * |cA|) * d ^ 2 * N) := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
    gcongr
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hvb' lead))
    last).trans (le_of_eq ?_))
  rw [hE]; field_simp; ring

/-- **Theorem 1.** -/
theorem terminal_velocity (h1 : H1 φ φ₁ φ₂ σ) (h2 : H2 φ φ₁ φ₂ K δ t₀ D) :
    IntegrableOn (fun s => Real.exp (-φ s)) (Ioi 0) ∧
    ∃ C L₀, 0 < C ∧ 0 < L₀ ∧ ∀ L ≥ L₀, ∃ T ≥ t₀, φ₁ T = L * Real.exp (-φ T) ∧
      (∀ t > T, φ₁ t ≠ L * Real.exp (-φ t)) ∧
      ∀ x y, Sol φ L x y → ∃ v, Tendsto y atTop (𝓝 v) ∧
        |v - Real.sqrt (2 * L * φ₁ T / Real.pi) * ((1 + cA * K (φ T))
          * (y 0 / L * Real.cos (L * tail φ 0 - Real.pi / 4 + Real.pi * K (φ T) / 4)
            - x 0 * Real.sin (L * tail φ 0 - Real.pi / 4 + Real.pi * K (φ T) / 4)))|
          ≤ C * Real.sqrt (2 * L * φ₁ T / Real.pi) * δ (φ T) ^ 2 * (|x 0| + |y 0 / L|) := by
  obtain ⟨t₁, ht, hg, hd⟩ := h2.exists_normalized h1
  have h2' := h2.mono h1 ht
  have hσ : σ / 2 < 1 := by linarith [h1.sigma_le]
  obtain ⟨C, L₀, hC, hL₀, h⟩ := main_normalized h1.half hσ h2' hg hd
  refine ⟨integrable_exp_neg h1 h2' hd, C, max L₀ (φ₁ t₁ * Real.exp (φ t₁)), hC,
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun L hL => ?_⟩
  obtain ⟨T, hT, hLT, hmax⟩ := exists_T h1 h2' hd ((le_max_right _ _).trans hL)
  have conv : ∀ t, φ₁ t = L * Real.exp (-φ t) ↔ φ₁ t * Real.exp (φ t) = L := by
    intro t
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_ne_zero _)]
  exact ⟨T, ht.trans hT, (conv T).2 hLT.symm, fun t htT he => hmax t htT ((conv t).1 he),
    fun x y hs => h L ((le_max_left _ _).trans hL) T hT hLT x y hs⟩

end SofteningSpring
