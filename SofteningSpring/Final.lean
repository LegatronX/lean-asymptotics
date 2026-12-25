module

public import SofteningSpring.Main
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

/-! # The published statements: Theorem 1 and the aging spring -/

open Set Filter Topology MeasureTheory Asymptotics
noncomputable section

namespace AgingSpring

/-- Hypothesis (H1): behaviour of the profile `φ` near `t = 0`. -/
structure ProfileNearZero (φ : ℝ → ℝ) (σ : ℝ) : Prop where
  continuousOn : ContinuousOn φ (Ici 0)
  contDiffOn : ContDiffOn ℝ 2 φ (Ioi 0)
  map_zero : φ 0 = 0
  sigma_pos : 0 < σ
  sigma_le_one : σ ≤ 1
  isBigO_zero : φ =O[𝓝[>] 0] fun t => t ^ σ
  isBigO_one : (fun t => t * deriv φ t) =O[𝓝[>] 0] fun t => t ^ σ
  isBigO_two : (fun t => t ^ 2 * deriv (deriv φ) t) =O[𝓝[>] 0] fun t => t ^ σ

/-- Hypothesis (H2): behaviour of `φ` at infinity, with curvature function `K` and gauge `δ`. -/
structure ProfileAtInfinity (φ K δ : ℝ → ℝ) (t₀ D : ℝ) : Prop where
  t₀_pos : 0 < t₀
  deriv_pos : ∀ t ≥ t₀, 0 < deriv φ t
  tendsto : Tendsto φ atTop atTop
  curvature : ∀ t ≥ t₀, deriv (deriv φ) t / deriv φ t ^ 2 = K (φ t)
  gauge_mem : ∀ g ≥ φ t₀, δ g ∈ Ioc (0 : ℝ) 1
  gauge_antitone : AntitoneOn δ (Ici (φ t₀))
  gauge_tendsto : Tendsto δ atTop (𝓝 0)
  gauge_doubling : ∀ g ≥ φ t₀, δ g ≤ D * δ (2 * g)
  curvature_le : ∀ g ≥ φ t₀, |K g| ≤ δ g
  curvature_osc : ∀ g ≥ φ t₀, ∀ h ≥ g, |K h - K g| ≤ δ g ^ 2 * (h - g)

/-- `x` solves `x'' + q x = 0` on `[0, ∞)`, with `x(0) = a`, `x'(0) = b`; `x'` is its derivative
(one-sided at `0`). -/
structure IsMotion (q : ℝ → ℝ) (a b : ℝ) (x x' : ℝ → ℝ) : Prop where
  deriv_x : ∀ t ≥ 0, HasDerivWithinAt x (x' t) (Ici 0) t
  deriv_x' : ∀ t ≥ 0, HasDerivWithinAt x' (-(q t * x t)) (Ici 0) t
  init_x : x 0 = a
  init_x' : x' 0 = b

/-- The constant `A = (1 + γ - log 2)/2`. -/
def constA : ℝ := (1 + Real.eulerMascheroniConstant - Real.log 2) / 2

/-- The bracket `(1 + Aκ)(b cos θ - a sin θ)`, `θ = Φ - π/4 + πκ/4`. -/
def bracket (Φ κ a b : ℝ) : ℝ :=
  (1 + constA * κ) * (b * Real.cos (Φ - Real.pi / 4 + Real.pi * κ / 4)
    - a * Real.sin (Φ - Real.pi / 4 + Real.pi * κ / 4))

open SofteningSpring

lemma ProfileNearZero.toH1 {φ : ℝ → ℝ} {σ : ℝ} (h : ProfileNearZero φ σ) :
    H1 φ (deriv φ) (deriv (deriv φ)) σ := by
  have o : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have c1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := h.contDiffOn.deriv_of_isOpen o (by norm_num)
  exact
  { cont := h.continuousOn
    zero := h.map_zero
    deriv1 := fun t ht => ((h.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (o.mem_nhds ht)).hasDerivAt
    deriv2 := fun t ht => ((c1.differentiableOn (by norm_num)).differentiableAt
      (o.mem_nhds ht)).hasDerivAt
    cont2 := c1.continuousOn_deriv_of_isOpen o le_rfl
    sigma_pos := h.sigma_pos
    sigma_le := h.sigma_le_one
    bigO := h.isBigO_zero
    bigO1 := h.isBigO_one
    bigO2 := h.isBigO_two }

lemma ProfileAtInfinity.toH2 {φ K δ : ℝ → ℝ} {σ t₀ D : ℝ} (h1 : ProfileNearZero φ σ)
    (h : ProfileAtInfinity φ K δ t₀ D) :
    ∃ t₁ ≥ t₀, H2 φ (deriv φ) (deriv (deriv φ)) K δ t₁ D := by
  obtain ⟨t₁, ht, hp⟩ := ((eventually_ge_atTop t₀).and
    (h.tendsto.eventually (eventually_gt_atTop 0))).exists
  have hg : φ t₀ ≤ φ t₁ := le_of_deriv_nonneg ht
    (fun x hx => h1.toH1.deriv1 x (h.t₀_pos.trans_le hx.1)) (fun x hx => (h.deriv_pos x hx.1).le)
  refine ⟨t₁, ht, ?_⟩
  exact
  { t0_pos := h.t₀_pos.trans_le ht
    g0_pos := hp
    slope_pos := fun t h' => h.deriv_pos t (ht.trans h')
    tendsto := h.tendsto
    curv := fun t h' => by
      have := (h.deriv_pos t (ht.trans h')).ne'
      rw [← h.curvature t (ht.trans h')]; field_simp
    delta_pos := fun g h' => (h.gauge_mem g (hg.trans h')).1
    delta_le := fun g h' => (h.gauge_mem g (hg.trans h')).2
    delta_anti := h.gauge_antitone.mono (Ici_subset_Ici.2 hg)
    delta_lim := h.gauge_tendsto
    doubling := fun g h' => h.gauge_doubling g (hg.trans h')
    K_le := fun g h' => h.curvature_le g (hg.trans h')
    K_osc := fun g h' => h.curvature_osc g (hg.trans h') }

lemma IsMotion.toSol {φ : ℝ → ℝ} {L a b : ℝ} {x x' : ℝ → ℝ}
    (h : IsMotion (fun t => L ^ 2 * Real.exp (-2 * φ t)) a b x x') : Sol φ L x x' where
  contx := fun t ht => (h.deriv_x t ht).continuousWithinAt
  conty := fun t ht => (h.deriv_x' t ht).continuousWithinAt
  dx := fun t ht => (h.deriv_x t ht.le).hasDerivAt (Ici_mem_nhds ht)
  dy := fun t ht => by
    have h3 := (h.deriv_x' t ht.le).hasDerivAt (Ici_mem_nhds ht)
    convert! h3 using 1
    have : Real.exp (-2 * φ t) = Real.exp (-φ t) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [this]; ring

/-- **Theorem 1.** Terminal velocity for a general profile. For large `lam`, `T lam` is the largest
root of `φ'(T) = lam e^(-φ(T))`, and every solution of `x'' + lam² e^(-2φ) x = 0`, `x(0) = a`,
`x'(0) = lam b` has a limiting velocity, given by the formula with an error at most
`C δ(φ(T))² (|a| + |b|)` times the scale `√(2 lam φ'(T)/π)`; `C` does not depend on `a, b`. -/
theorem terminal_velocity {φ K δ : ℝ → ℝ} {σ t₀ D : ℝ}
    (h1 : ProfileNearZero φ σ) (h2 : ProfileAtInfinity φ K δ t₀ D) :
    IntegrableOn (fun t => Real.exp (-φ t)) (Ioi 0) ∧
    ∃ T : ℝ → ℝ, Tendsto T atTop atTop ∧ Tendsto (fun lam => φ (T lam)) atTop atTop ∧
    ∃ C > 0, ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      IsGreatest {t | 0 < t ∧ deriv φ t = lam * Real.exp (-φ t)} (T lam) ∧ t₀ ≤ T lam ∧
      ∀ (a b : ℝ) (x x' : ℝ → ℝ),
        IsMotion (fun t => lam ^ 2 * Real.exp (-2 * φ t)) a (lam * b) x x' →
        ∃ v, Tendsto x' atTop (𝓝 v) ∧
          |v - Real.sqrt (2 * lam * deriv φ (T lam) / Real.pi)
              * bracket (lam * ∫ t in Ioi 0, Real.exp (-φ t))
                  (deriv (deriv φ) (T lam) / deriv φ (T lam) ^ 2) a b|
            ≤ C * Real.sqrt (2 * lam * deriv φ (T lam) / Real.pi)
                * (δ (φ (T lam)) ^ 2 * (|a| + |b|)) := by
  obtain ⟨t₁, ht₁, h2'⟩ := h2.toH2 h1
  have h1' := h1.toH1
  obtain ⟨hi, C, L₀, hC, hL₀, h⟩ := SofteningSpring.terminal_velocity h1' h2'
  refine ⟨hi, ?_⟩
  choose! T hT1 hT2 hT3 hT4 using h
  have hTt : Tendsto T atTop atTop := by
    obtain ⟨t₂, ht₂, -, hd⟩ := h2'.exists_normalized h1'
    have h2'' := h2'.mono h1' ht₂
    refine tendsto_atTop.2 fun M => ?_
    set M' := max M t₂ with hM'
    have hM2 : t₂ ≤ M' := le_max_right _ _
    filter_upwards [eventually_ge_atTop L₀,
      eventually_ge_atTop (deriv φ M' * Real.exp (φ M'))] with L hL hLM
    refine (le_max_left M t₂).trans ?_
    obtain ⟨r, hr, hrL, -⟩ := exists_T h1' (h2''.mono h1' hM2)
      ((h2''.delta_anti self_mem_Ici ((h2''.strictMonoOn h1').monotoneOn self_mem_Ici hM2 hM2)
        ((h2''.strictMonoOn h1').monotoneOn self_mem_Ici hM2 hM2)).trans hd) hLM
    by_contra hcon
    push Not at hcon
    refine hT3 L hL r (hcon.trans_le hr) ?_
    rw [hrL, mul_assoc, ← Real.exp_add]; simp
  refine ⟨T, hTt, h2.tendsto.comp hTt, C, hC, L₀, hL₀, fun lam hl => ⟨⟨⟨?_, hT2 lam hl⟩, ?_⟩,
    ht₁.trans (hT1 lam hl), ?_⟩⟩
  · exact h2'.t0_pos.trans_le (hT1 lam hl)
  · intro t ht
    by_contra hcon
    push Not at hcon
    exact hT3 lam hl t hcon ht.2
  · intro a b x x' hm
    obtain ⟨v, hv, hb⟩ := hT4 lam hl x x' hm.toSol
    refine ⟨v, hv, ?_⟩
    have hl0 : lam ≠ 0 := (lt_of_lt_of_le hL₀ hl).ne'
    have hb0 : lam * b / lam = b := by field_simp
    rw [hm.init_x, hm.init_x', hb0, ← h2.curvature _ (ht₁.trans (hT1 lam hl))] at hb
    rw [← mul_assoc]
    exact hb

/-! ## The aging spring -/

lemma deriv_power {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t ^ p / 2) (p / 2 * t ^ (p - 1)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).div_const 2
  convert! h using 1; ring

lemma deriv_power_two {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv fun t : ℝ => t ^ p / 2) (p * (p - 1) / 2 * t ^ (p - 2)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul (p / 2)
  have h' : HasDerivAt (fun t : ℝ => p / 2 * t ^ (p - 1)) (p * (p - 1) / 2 * t ^ (p - 2)) t := by
    convert! h using 1
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using (deriv_power hs).deriv

lemma power_nearZero {p : ℝ} (hp : 0 < p) :
    ProfileNearZero (fun t => t ^ p / 2) (min p 1) := by
  have hO : ∀ c : ℝ, (fun t : ℝ => c * t ^ p) =O[𝓝[>] 0] fun t => t ^ min p 1 := by
    intro c
    refine (IsBigO.of_bound 1 ?_).const_mul_left c
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (min_le_left _ _)
  constructor
  · exact ((Real.continuous_rpow_const hp.le).div_const 2).continuousOn
  · exact fun t ht => ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).div_const
      2).contDiffWithinAt
  · simp [Real.zero_rpow hp.ne']
  · exact lt_min hp one_pos
  · exact min_le_right _ _
  · exact (hO (1 / 2)).congr_left fun t => by ring
  · refine (hO (p / 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [(deriv_power ht').deriv, Real.rpow_sub_one ht'.ne']; field_simp
  · refine (hO (p * (p - 1) / 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [(deriv_power_two ht').deriv, Real.rpow_sub ht', Real.rpow_two]; field_simp

lemma power_curvature {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    deriv (deriv fun t : ℝ => t ^ p / 2) t / deriv (fun t : ℝ => t ^ p / 2) t ^ 2
      = (1 - 1 / p) / (t ^ p / 2) := by
  have h0 := (Real.rpow_pos_of_pos ht p).ne'
  rw [(deriv_power ht).deriv, (deriv_power_two ht).deriv, Real.rpow_sub_one ht.ne',
    Real.rpow_sub ht, Real.rpow_two]
  field_simp

lemma power_atInfinity {p : ℝ} (hp : 0 < p) :
    ProfileAtInfinity (fun t => t ^ p / 2) (fun g => (1 - 1 / p) / g)
      (fun g => (1 + |1 - 1 / p|) / g) ((2 * (1 + |1 - 1 / p|)) ^ (1 / p)) 2 := by
  set c := |1 - 1 / p| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  have ht0 : 0 < (2 * (1 + c)) ^ (1 / p) := by positivity
  have hg0 : ((2 * (1 + c)) ^ (1 / p)) ^ p / 2 = 1 + c := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]; ring
  have hpos : ∀ g ≥ 1 + c, 0 < g := fun g hg => by linarith
  constructor
  · exact ht0
  · intro t ht
    have := ht0.trans_le ht
    rw [(deriv_power this).deriv]; positivity
  · exact (tendsto_rpow_atTop hp).atTop_div_const two_pos
  · exact fun t ht => power_curvature hp (ht0.trans_le ht)
  · simp only [hg0]
    exact fun g hg => ⟨div_pos (by positivity) (hpos g hg), (div_le_one (hpos g hg)).2 hg⟩
  · simp only [hg0]
    intro g hg h _ hgh
    have := hpos g hg
    simp only; gcongr
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · simp only [hg0]
    intro g hg
    have := hpos g hg
    refine le_of_eq ?_
    field_simp
  · simp only [hg0]
    intro g hg
    have := hpos g hg
    rw [abs_div, abs_of_pos this, ← hc]
    gcongr; linarith
  · simp only [hg0]
    intro g hg h hgh
    have h1 := hpos g hg
    have h2 : 0 < h := h1.trans_le hgh
    have e : (1 - 1 / p) / h - (1 - 1 / p) / g = -((1 - 1 / p) * ((h - g) / (g * h))) := by
      field_simp; ring
    have hd : 0 ≤ h - g := sub_nonneg.2 hgh
    rw [e, abs_neg, abs_mul, ← hc, abs_of_nonneg (by positivity : 0 ≤ (h - g) / (g * h)), div_pow,
      div_mul_eq_mul_div, ← mul_div_assoc]
    calc c * (h - g) / (g * h) ≤ c * (h - g) / (g * g) := by gcongr
      _ ≤ (1 + c) ^ 2 * (h - g) / (g * g) := by gcongr; nlinarith
      _ = _ := by rw [sq g]

/-- **Corollary (aging spring).** For `x'' + e^(-ε t^p) x = 0`, `x(0) = a`, `x'(0) = b`, and `ε`
small: `u ε` is the largest root of the displayed equation, `u ε → ∞`, and the limiting velocity is
given with an error at most `C u⁻² (|a| + |b|)` times the scale `√(2/(π e^u))`; `C` does not depend
on `a, b`. -/
theorem aging_spring {p : ℝ} (hp : 0 < p) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) atTop ∧ ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsGreatest {w | 0 < w ∧ w + (1 - 1 / p) * Real.log w
        = 1 / p * Real.log (2 / ε) - Real.log p} (u ε) ∧
      ∀ (a b : ℝ) (x x' : ℝ → ℝ), IsMotion (fun t => Real.exp (-(ε * t ^ p))) a b x x' →
        ∃ v, Tendsto x' atTop (𝓝 v) ∧
          |v - Real.sqrt (2 / (Real.pi * Real.exp (u ε)))
              * bracket ((2 / ε) ^ (1 / p) * Real.Gamma (1 + 1 / p)) ((1 - 1 / p) / u ε) a b|
            ≤ C * Real.sqrt (2 / (Real.pi * Real.exp (u ε)))
                * ((u ε)⁻¹ ^ 2 * (|a| + |b|)) := by
  obtain ⟨-, T, hTt, huT, C, hC, L₀, hL₀, h⟩ :=
    terminal_velocity (power_nearZero hp) (power_atInfinity hp)
  set c := 1 + |1 - 1 / p| with hc
  have hc0 : 0 < c := by positivity
  -- the coupling
  set lam : ℝ → ℝ := fun ε => ε ^ (-(1 / p)) with hlam
  have hlt : Tendsto lam (𝓝[>] 0) atTop := by
    have h3 := (tendsto_rpow_atTop (one_div_pos.2 hp)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, hlam]
    rw [Real.inv_rpow (le_of_lt hε), Real.rpow_neg (le_of_lt hε)]
  refine ⟨fun ε => T (lam ε) ^ p / 2, huT.comp hlt, C * c ^ 2, by positivity,
    L₀ ^ (-p), by positivity, fun ε hε hε0 => ?_⟩
  have hl0 : 0 < lam ε := Real.rpow_pos_of_pos hε _
  have hlp : ε * lam ε ^ p = 1 := by
    simp only [hlam]
    rw [← Real.rpow_mul hε.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
    exact mul_inv_cancel₀ hε.ne'
  have hlL : L₀ ≤ lam ε := by
    have h3 : (L₀ ^ (-p)) ^ (-(1 / p)) ≤ ε ^ (-(1 / p)) :=
      Real.rpow_le_rpow_of_nonpos hε hε0 (by have := one_div_pos.2 hp; linarith)
    rwa [← Real.rpow_mul hL₀.le, show -p * -(1 / p) = 1 by field_simp, Real.rpow_one] at h3
  obtain ⟨⟨⟨hT0, hTe⟩, hTm⟩, -, hv⟩ := h (lam ε) hlL
  have hll : Real.log (lam ε) = -(1 / p) * Real.log ε := Real.log_rpow hε _
  -- the equation for `u`
  have equiv : ∀ t > 0, (deriv (fun t : ℝ => t ^ p / 2) t = lam ε * Real.exp (-(t ^ p / 2)) ↔
      t ^ p / 2 + (1 - 1 / p) * Real.log (t ^ p / 2)
        = 1 / p * Real.log (2 / ε) - Real.log p) := by
    intro t ht
    have htp := Real.rpow_pos_of_pos ht p
    have htp1 := Real.rpow_pos_of_pos ht (p - 1)
    rw [(deriv_power ht).deriv, ← Real.log_injOn_pos.eq_iff (by positivity : 0 < p / 2 * t ^ (p - 1))
      (by positivity : 0 < lam ε * Real.exp (-(t ^ p / 2))), Real.log_mul (by positivity) htp1.ne',
      Real.log_mul hl0.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hp.ne' two_ne_zero,
      Real.log_rpow ht, hll, Real.log_div htp.ne' two_ne_zero, Real.log_rpow ht,
      Real.log_div two_ne_zero hε.ne']
    have hp0 := hp.ne'
    have e : t ^ p / 2 + (1 - 1 / p) * (p * Real.log t - Real.log 2)
        - (1 / p * (Real.log 2 - Real.log ε) - Real.log p)
        = (Real.log p - Real.log 2 + (p - 1) * Real.log t)
          - (-(1 / p) * Real.log ε + -(t ^ p / 2)) := by
      field_simp; ring
    constructor <;> intro h5 <;> linarith
  have hu0 : 0 < T (lam ε) ^ p / 2 := by positivity
  refine ⟨⟨⟨hu0, (equiv _ hT0).1 hTe⟩, ?_⟩, ?_⟩
  · rintro w ⟨hw, hwe⟩
    have hs : ((2 * w) ^ (1 / p)) ^ p / 2 = w := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]; ring
    have hs0 : 0 < (2 * w) ^ (1 / p) := by positivity
    have h5 := hTm ⟨hs0, (equiv _ hs0).2 (by rw [hs]; exact hwe)⟩
    have h6 : ((2 * w) ^ (1 / p)) ^ p ≤ T (lam ε) ^ p := Real.rpow_le_rpow hs0.le h5 hp.le
    change w ≤ T (lam ε) ^ p / 2
    linarith
  · intro a b x x' hm
    set l := lam ε with hl
    have hmaps : ∀ s ∈ Ici (0 : ℝ), l * s ∈ Ici (0 : ℝ) := fun s hs => mul_nonneg hl0.le hs
    have hlin : ∀ s : ℝ, HasDerivWithinAt (fun s : ℝ => l * s) l (Ici 0) s := fun s => by
      simpa using ((hasDerivAt_id s).const_mul l).hasDerivWithinAt (s := Ici 0)
    have hm' : IsMotion (fun t => l ^ 2 * Real.exp (-2 * (t ^ p / 2))) a (l * b)
        (fun s => x (l * s)) (fun s => l * x' (l * s)) := by
      constructor
      · intro s hs
        have h5 := (hm.deriv_x (l * s) (hmaps s hs)).comp s (hlin s) hmaps
        convert! h5 using 1; ring
      · intro s hs
        have h5 := ((hm.deriv_x' (l * s) (hmaps s hs)).comp s (hlin s) hmaps).const_mul l
        convert! h5 using 1
        have e : ε * (l * s) ^ p = s ^ p := by
          rw [Real.mul_rpow hl0.le hs, ← mul_assoc, hlp, one_mul]
        rw [e, show -2 * (s ^ p / 2) = -s ^ p by ring]; ring
      · simp only [mul_zero]; exact hm.init_x
      · simp only [mul_zero]; rw [hm.init_x']
    obtain ⟨v, hv1, hv2⟩ := hv a b _ _ hm'
    refine ⟨v / l, ?_, ?_⟩
    · have h5 := (hv1.div_const l).comp (tendsto_id.atTop_div_const hl0)
      refine h5.congr fun s => ?_
      simp only [Function.comp_apply, id]
      rw [mul_div_cancel₀ _ hl0.ne']; field_simp
    · rw [power_curvature hp hT0, hTe] at hv2
      have hint : l * ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ p / 2))
          = (2 / ε) ^ (1 / p) * Real.Gamma (1 + 1 / p) := by
        have h6 := integral_exp_neg_mul_rpow hp (b := 1 / 2) (by norm_num)
        have e : (fun t : ℝ => Real.exp (-(t ^ p / 2)))
            = fun t : ℝ => Real.exp (-(1 / 2) * t ^ p) := by
          ext t; congr 1; ring
        rw [e, h6, hl]
        simp only [hlam]
        rw [Real.div_rpow two_pos.le hε.le, Real.rpow_neg hε.le, add_comm (1 : ℝ),
          show -1 / p = -(1 / p) by ring, one_div 2, Real.inv_rpow two_pos.le,
          Real.rpow_neg two_pos.le, inv_inv]
        ring
      rw [hint] at hv2
      set w := T l ^ p / 2 with hw
      have hsq : Real.sqrt (2 * l * (l * Real.exp (-w)) / Real.pi)
          = l * Real.sqrt (2 / (Real.pi * Real.exp w)) := by
        rw [← Real.sqrt_sq hl0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0.le]
        congr 1; rw [Real.exp_neg]; field_simp
      rw [hsq] at hv2
      set S := Real.sqrt (2 / (Real.pi * Real.exp w))
      set Bk := bracket ((2 / ε) ^ (1 / p) * Real.Gamma (1 + 1 / p)) ((1 - 1 / p) / w) a b
      change |v / l - S * Bk| ≤ C * c ^ 2 * S * (w⁻¹ ^ 2 * (|a| + |b|))
      have e : v / l - S * Bk = (v - l * S * Bk) / l := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      refine hv2.trans (le_of_eq ?_)
      rw [div_eq_mul_inv c w]; ring

end AgingSpring
