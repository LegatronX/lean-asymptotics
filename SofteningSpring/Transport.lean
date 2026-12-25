module

public import SofteningSpring.Profile
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # A transport lemma of Grönwall type -/

open Set Filter Topology
noncomputable section

namespace SofteningSpring

/-- If `|f'| ≤ g'`, the increment of `f` is at most that of `g`. -/
lemma abs_sub_le_of_abs_deriv_le {f f' g g' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc s t, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc s t, |f' x| ≤ g' x) : |f t - f s| ≤ g t - g s := by
  have h1 := le_of_deriv_nonneg hst (fun x hx => (hg x hx).sub (hf x hx))
    (fun x hx => by have := (abs_le.1 (h x hx)).2; linarith)
  have h2 := le_of_deriv_nonneg hst (fun x hx => (hg x hx).add (hf x hx))
    (fun x hx => by have := (abs_le.1 (h x hx)).1; linarith)
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  rw [abs_le]; constructor <;> linarith

lemma transport_bound {α β α' β' G G' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (ha : ∀ x ∈ Icc s t, HasDerivAt α (α' x) x) (hb : ∀ x ∈ Icc s t, HasDerivAt β (β' x) x)
    (hG : ∀ x ∈ Icc s t, HasDerivAt G (G' x) x)
    (h1 : ∀ x ∈ Icc s t, |α' x| ≤ G' x * (|α x| + |β x|))
    (h2 : ∀ x ∈ Icc s t, |β' x| ≤ G' x * (|α x| + |β x|)) :
    |α t| + |β t| ≤ 2 * Real.exp (2 * (G t - G s)) * (|α s| + |β s|) := by
  have hN : ∀ x ∈ Icc s t, HasDerivAt
      (fun x => -((α x ^ 2 + β x ^ 2) * Real.exp (-(4 * (G x - G s)))))
      (-((2 * α x * α' x + 2 * β x * β' x) * Real.exp (-(4 * (G x - G s)))
        - (α x ^ 2 + β x ^ 2) * (4 * G' x * Real.exp (-(4 * (G x - G s)))))) x := by
    intro x hx
    have h := ((((ha x hx).pow 2).add ((hb x hx).pow 2)).mul
      ((((hG x hx).sub_const (G s)).const_mul 4).neg.exp)).neg
    convert! h using 1
    simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    push_cast; ring
  have h := le_of_deriv_nonneg hst hN (fun x hx => by
    have e := Real.exp_pos (-(4 * (G x - G s)))
    have a1 := h1 x hx
    have a2 := h2 x hx
    have b1 : α x * α' x ≤ |α x| * (G' x * (|α x| + |β x|)) :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have b2 : β x * β' x ≤ |β x| * (G' x * (|α x| + |β x|)) :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have hsq : (|α x| + |β x|) ^ 2 ≤ 2 * (α x ^ 2 + β x ^ 2) := by
      rw [← sq_abs (α x), ← sq_abs (β x)]; nlinarith [sq_nonneg (|α x| - |β x|)]
    rcases (add_nonneg (abs_nonneg (α x)) (abs_nonneg (β x))).eq_or_lt with h0 | h0
    · have z1 : |α x| = 0 := by linarith [abs_nonneg (α x), abs_nonneg (β x)]
      have z2 : |β x| = 0 := by linarith [abs_nonneg (α x), abs_nonneg (β x)]
      rw [abs_eq_zero] at z1 z2
      simp [z1, z2]
    · have g0 : 0 ≤ G' x := by
        by_contra hn
        push Not at hn
        have := abs_nonneg (α' x)
        nlinarith
      have : 2 * α x * α' x + 2 * β x * β' x ≤ 4 * G' x * (α x ^ 2 + β x ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq g0]
      nlinarith [mul_le_mul_of_nonneg_right this e.le])
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have h' : (α t ^ 2 + β t ^ 2) ≤ (α s ^ 2 + β s ^ 2) * Real.exp (4 * (G t - G s)) := by
    have e := Real.exp_pos (4 * (G t - G s))
    rw [Real.exp_neg] at h
    have h3 : (α t ^ 2 + β t ^ 2) * (Real.exp (4 * (G t - G s)))⁻¹ ≤ α s ^ 2 + β s ^ 2 := by
      linarith
    rwa [← div_eq_mul_inv, div_le_iff₀ e] at h3
  have e4 : Real.exp (4 * (G t - G s)) = Real.exp (2 * (G t - G s)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e4] at h'
  have e := Real.exp_pos (2 * (G t - G s))
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have i1 : (|α t| + |β t|) ^ 2 ≤ 2 * (α t ^ 2 + β t ^ 2) := by
    rw [← sq_abs (α t), ← sq_abs (β t)]; nlinarith [sq_nonneg (|α t| - |β t|)]
  have i2 : α s ^ 2 + β s ^ 2 ≤ (|α s| + |β s|) ^ 2 := by
    rw [← sq_abs (α s), ← sq_abs (β s)]
    nlinarith [mul_nonneg (abs_nonneg (α s)) (abs_nonneg (β s))]
  calc _ ≤ 2 * (α t ^ 2 + β t ^ 2) := i1
    _ ≤ 2 * ((α s ^ 2 + β s ^ 2) * Real.exp (2 * (G t - G s)) ^ 2) := by gcongr
    _ ≤ 4 * ((|α s| + |β s|) ^ 2 * Real.exp (2 * (G t - G s)) ^ 2) := by
        have : (α s ^ 2 + β s ^ 2) * Real.exp (2 * (G t - G s)) ^ 2
          ≤ (|α s| + |β s|) ^ 2 * Real.exp (2 * (G t - G s)) ^ 2 := by gcongr
        have : 0 ≤ (|α s| + |β s|) ^ 2 * Real.exp (2 * (G t - G s)) ^ 2 := by positivity
        linarith
    _ = _ := by ring

/-- The coefficients move by at most the total mass of `G`. -/
lemma transport {α β α' β' G G' : ℝ → ℝ} {s t B : ℝ} (hst : s ≤ t)
    (ha : ∀ x ∈ Icc s t, HasDerivAt α (α' x) x) (hb : ∀ x ∈ Icc s t, HasDerivAt β (β' x) x)
    (hG : ∀ x ∈ Icc s t, HasDerivAt G (G' x) x) (hG0 : ∀ x ∈ Icc s t, 0 ≤ G' x)
    (h1 : ∀ x ∈ Icc s t, |α' x| ≤ G' x * (|α x| + |β x|))
    (h2 : ∀ x ∈ Icc s t, |β' x| ≤ G' x * (|α x| + |β x|)) (hB : G t - G s ≤ B) :
    (∀ x ∈ Icc s t, |α x| + |β x| ≤ 2 * Real.exp (2 * B) * (|α s| + |β s|)) ∧
    |α t - α s| ≤ 2 * Real.exp (2 * B) * (|α s| + |β s|) * (G t - G s) ∧
    |β t - β s| ≤ 2 * Real.exp (2 * B) * (|α s| + |β s|) * (G t - G s) := by
  have hb0 : ∀ x ∈ Icc s t, |α x| + |β x| ≤ 2 * Real.exp (2 * B) * (|α s| + |β s|) := by
    intro x hx
    have hsub : Icc s x ⊆ Icc s t := Icc_subset_Icc_right hx.2
    have h := transport_bound hx.1 (fun y hy => ha y (hsub hy)) (fun y hy => hb y (hsub hy))
      (fun y hy => hG y (hsub hy)) (fun y hy => h1 y (hsub hy)) (fun y hy => h2 y (hsub hy))
    have hm := le_of_deriv_nonneg hx.2
      (fun y hy => hG y ⟨hx.1.trans hy.1, hy.2⟩) (fun y hy => hG0 y ⟨hx.1.trans hy.1, hy.2⟩)
    refine h.trans ?_
    gcongr; linarith
  set M := 2 * Real.exp (2 * B) * (|α s| + |β s|)
  have key : ∀ f f' : ℝ → ℝ, (∀ x ∈ Icc s t, HasDerivAt f (f' x) x) →
      (∀ x ∈ Icc s t, |f' x| ≤ G' x * (|α x| + |β x|)) → |f t - f s| ≤ M * (G t - G s) := by
    intro f f' hf hf'
    have h := abs_sub_le_of_abs_deriv_le hst hf (fun x hx => (hG x hx).const_mul M)
      (fun x hx => (hf' x hx).trans (by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hb0 x hx) (hG0 x hx)))
    linarith
  exact ⟨hb0, key α α' ha h1, key β β' hb h2⟩

end SofteningSpring
