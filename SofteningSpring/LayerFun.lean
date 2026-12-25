module

public import SofteningSpring.Bessel

@[expose] public section

/-! # The first-order layer function -/

open Set Filter Topology
noncomputable section

namespace SofteningSpring

/-- `(γ - log 2)/2`. -/
def cE : ℝ := (Real.eulerMascheroniConstant - Real.log 2) / 2

/-- First-order layer function in the variable `z = e^(-(φ-u))`. -/
def g1 (z : ℝ) : ℝ :=
  (Real.log z - 1) * (z * dJ z) + Real.log z / 2 * bJ z - Real.pi / 4 * bY z + cE * bJ z

/-- `z g1'(z)`. -/
def dg1 (z : ℝ) : ℝ :=
  z * dJ z - (Real.log z - 1) * (z ^ 2 * bJ z) + bJ z / 2 + Real.log z / 2 * (z * dJ z)
    - Real.pi / 4 * (z * dY z) + cE * (z * dJ z)

lemma hasDerivAt_mul_dJ {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => z * dJ z) (-(z * bJ z)) z := by
  have h := (hasDerivAt_id z).mul (hasDerivAt_dJ hz)
  convert! h using 1
  have := hz.ne'
  simp; field_simp; ring

lemma hasDerivAt_mul_dY {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => z * dY z) (-(z * bY z)) z := by
  have h := (hasDerivAt_id z).mul (hasDerivAt_dY hz)
  convert! h using 1
  have := hz.ne'
  simp; field_simp; ring

lemma hasDerivAt_g1 {z : ℝ} (hz : 0 < z) : HasDerivAt g1 (dg1 z / z) z := by
  have hl := Real.hasDerivAt_log hz.ne'
  have h := ((((hl.sub_const 1).mul (hasDerivAt_mul_dJ hz)).add
    ((hl.div_const 2).mul (hasDerivAt_bJ hz))).sub
    ((hasDerivAt_bY hz).const_mul (Real.pi / 4))).add ((hasDerivAt_bJ hz).const_mul cE)
  convert! h using 1
  have := hz.ne'
  unfold dg1; field_simp; ring

lemma hasDerivAt_dg1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt dg1 ((-(z ^ 2 * g1 z) - 2 * Real.log z * z ^ 2 * bJ z + z * dJ z) / z) z := by
  have hl := Real.hasDerivAt_log hz.ne'
  have hd := hasDerivAt_mul_dJ hz
  have hj := hasDerivAt_bJ hz
  have h := (((((hd.sub ((hl.sub_const 1).mul (((hasDerivAt_id z).pow 2).mul hj))).add
    (hj.div_const 2)).add ((hl.div_const 2).mul hd)).sub
    ((hasDerivAt_mul_dY hz).const_mul (Real.pi / 4))).add (hd.const_mul cE))
  convert! h using 1
  have := hz.ne'
  unfold g1
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  field_simp; push_cast; ring

/-- A continuous function on `(0,1]` with a limit at `0` is bounded. -/
lemma exists_bound_of_tendsto {f : ℝ → ℝ} {l : ℝ} (hc : ContinuousOn f (Ioi 0))
    (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) : ∃ M, 1 ≤ M ∧ ∀ z ∈ Ioc (0 : ℝ) 1, |f z| ≤ M := by
  obtain ⟨r, hr, hr2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.1
    (hl.abs.eventually (gt_mem_nhds (lt_add_one |l|))))
  have hr0 : (0 : ℝ) < r := hr
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r) (b := 1)).exists_bound_of_continuousOn (f := f)
    (hc.mono fun x hx => hr0.trans_le hx.1)
  refine ⟨max (|l| + 1) M, le_max_of_le_left (by linarith [abs_nonneg l]), fun z hz => ?_⟩
  rcases le_total z r with hzr | hzr
  · exact (le_of_lt (hr2 ⟨hz.1, hzr⟩)).trans (le_max_left _ _)
  · exact (hM z ⟨hzr, hz.2⟩).trans (le_max_right _ _)

lemma abs_log_mul_le {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : |Real.log z| * z ≤ 1 := by
  have h := Real.abs_log_mul_self_lt z hz.1 hz.2
  rw [abs_mul, abs_of_pos hz.1] at h
  exact h.le

/-- `z Y₀'(z) = 2/π + O(z)`. -/
lemma exists_dY_bound : ∃ M, 1 ≤ M ∧ ∀ z ∈ Ioc (0 : ℝ) 1, |z * dY z - 2 / Real.pi| ≤ M * z := by
  have hid : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto _)
  have hl : Tendsto (fun z => z * bY z) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hid.mul tendsto_bY_zero
    have h2 : Tendsto (fun z : ℝ => z * Real.log z) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0)
      simp only [Real.log_zero, mul_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have h3 := (h1.add (h2.const_mul (2 / Real.pi))).add
      (hid.const_mul (2 / Real.pi * (Real.eulerMascheroniConstant - Real.log 2)))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun z => ?_
    ring
  have hc : ContinuousOn (fun z => z * bY z) (Ioi 0) := fun z hz =>
    (continuousAt_id.mul (hasDerivAt_bY hz).continuousAt).continuousWithinAt
  obtain ⟨M, hM1, hM⟩ := exists_bound_of_tendsto hc hl
  refine ⟨M, hM1, fun z hz => ?_⟩
  exact abs_sub_le_of_tendsto_zero (f := fun z => z * dY z) hz.1
    (fun x hx => hasDerivAt_mul_dY hx.1)
    (fun x hx => by rw [abs_neg]; exact hM x ⟨hx.1, hx.2.trans hz.2⟩) tendsto_mul_dY_zero

/-- All the bounds on the layer functions which are used. -/
lemma layer_bounds : ∃ M, 1 ≤ M ∧ (∀ z ∈ Ioc (0 : ℝ) 1,
    |bJ z| ≤ M ∧ |z * dJ z| ≤ M * z ^ 2 ∧ |g1 z| ≤ M ∧ |dg1 z| ≤ M * z) ∧
    Tendsto g1 (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM1, hM⟩ := exists_bJ_sq_bound
  obtain ⟨N, hN1, hN⟩ := exists_dY_bound
  have hid : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto _)
  have hdj : ∀ z ∈ Ioc (0 : ℝ) 1, |z * dJ z| ≤ M * z ^ 2 := fun z hz => by
    rw [abs_mul, abs_of_pos hz.1]
    have := mul_le_mul_of_nonneg_left (hM z hz).2.1 hz.1.le
    linarith [sq z, this]
  -- the part of `g1` other than the Bessel limit
  have hsmall : ∀ z ∈ Ioc (0 : ℝ) 1,
      |(Real.log z - 1) * (z * dJ z) + (Real.log z / 2 + cE) * (bJ z - 1)|
        ≤ (3 + |cE|) * M * z := by
    intro z hz
    have hl := abs_log_mul_le hz
    have h1 := hdj z hz
    have h2 := (hM z hz).2.2
    have hz0 := hz.1
    have a1 : |Real.log z - 1| ≤ |Real.log z| + 1 := (abs_sub _ _).trans (by simp)
    have a2 : |Real.log z / 2 + cE| ≤ |Real.log z| + |cE| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith [abs_nonneg (Real.log z)]
    calc _ ≤ |Real.log z - 1| * |z * dJ z| + |Real.log z / 2 + cE| * |bJ z - 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (|Real.log z| + 1) * (M * z ^ 2) + (|Real.log z| + |cE|) * (M * z ^ 2) := by gcongr
      _ = 2 * M * z * (|Real.log z| * z) + (1 + |cE|) * M * z * z := by ring
      _ ≤ 2 * M * z * 1 + (1 + |cE|) * M * z * 1 := by have := hz.2; gcongr
      _ = _ := by ring
  have hlim : Tendsto g1 (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z => (Real.log z - 1) * (z * dJ z)
        + (Real.log z / 2 + cE) * (bJ z - 1)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z => (3 + |cE|) * M * z) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with z hz using hsmall z hz
      · simpa using hid.const_mul ((3 + |cE|) * M)
    have h2 := h1.sub (tendsto_bY_zero.const_mul (Real.pi / 4))
    simp only [mul_zero, sub_zero] at h2
    refine h2.congr fun z => ?_
    have := Real.pi_pos.ne'
    unfold g1 cE; field_simp; ring
  have hcg : ContinuousOn g1 (Ioi 0) := fun z hz =>
    (hasDerivAt_g1 hz).continuousAt.continuousWithinAt
  obtain ⟨P, hP1, hP⟩ := exists_bound_of_tendsto hcg hlim
  have hdg : ∀ z ∈ Ioc (0 : ℝ) 1, |dg1 z| ≤ ((5 + |cE|) * M + N) * z := by
    intro z hz
    have hl := abs_log_mul_le hz
    have h1 := hdj z hz
    have h2 := (hM z hz).2.2
    have h0 := (hM z hz).1
    have h3 := hN z hz
    have hz0 := hz.1
    have hp := Real.pi_pos
    have e : dg1 z = (1 + cE + Real.log z / 2) * (z * dJ z)
        - (Real.log z - 1) * (z ^ 2 * bJ z) + (bJ z - 1) / 2
        - Real.pi / 4 * (z * dY z - 2 / Real.pi) := by
      unfold dg1; field_simp; ring
    have a1 : |Real.log z - 1| ≤ |Real.log z| + 1 := (abs_sub _ _).trans (by simp)
    have a2 : |1 + cE + Real.log z / 2| ≤ 1 + |cE| + |Real.log z| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by simp)) ?_)
      rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith [abs_nonneg (Real.log z)]
    have b1 : |(1 + cE + Real.log z / 2) * (z * dJ z)| ≤ (2 + |cE|) * M * z := by
      rw [abs_mul]
      calc _ ≤ (1 + |cE| + |Real.log z|) * (M * z ^ 2) := by gcongr
        _ = M * z * (|Real.log z| * z) + (1 + |cE|) * M * z * z := by ring
        _ ≤ M * z * 1 + (1 + |cE|) * M * z * 1 := by have := hz.2; gcongr
        _ = _ := by ring
    have b2 : |(Real.log z - 1) * (z ^ 2 * bJ z)| ≤ 2 * M * z := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hz0 2)]
      calc _ ≤ (|Real.log z| + 1) * (z ^ 2 * M) := by gcongr
        _ = M * z * (|Real.log z| * z) + M * z * z := by ring
        _ ≤ M * z * 1 + M * z * 1 := by have := hz.2; gcongr
        _ = _ := by ring
    have b3 : |(bJ z - 1) / 2| ≤ M * z := by
      rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
      have : M * z ^ 2 ≤ M * z := by have := hz.2; nlinarith [mul_pos (by linarith : 0 < M) hz0]
      linarith [abs_nonneg (bJ z - 1)]
    have b4 : |Real.pi / 4 * (z * dY z - 2 / Real.pi)| ≤ N * z := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 4)]
      have : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
      calc _ ≤ 1 * (N * z) := by gcongr
        _ = _ := one_mul _
    rw [e]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add b1 b2)) b3)) b4
      _ = _ := by ring
  refine ⟨(5 + |cE|) * M + N + P, by nlinarith [abs_nonneg cE], fun z hz => ?_, hlim⟩
  have hz0 := hz.1
  have c1 : M ≤ (5 + |cE|) * M + N + P := by nlinarith [abs_nonneg cE]
  refine ⟨(hM z hz).1.trans c1, (hdj z hz).trans (by gcongr), (hP z hz).trans ?_,
    (hdg z hz).trans ?_⟩
  · nlinarith [abs_nonneg cE]
  · exact mul_le_mul_of_nonneg_right (by linarith) hz0.le

end SofteningSpring
