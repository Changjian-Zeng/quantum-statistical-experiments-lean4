import QuantumCommon.GapField

/-! Rotated samples close to at least one of the centers. -/
noncomputable section
namespace QuantumCommon
open scoped Classical

variable {I J : Type} [Fintype I] {q U R N p : ℕ} {w : J → I → ℝ}

def gapBad (q U R : ℕ) (τ : ℝ) (C : J → Finset ℝ) (j : J) (b : Fin U) :
    Finset (Fin q) := Finset.univ.filter fun a =>
  ∃ y ∈ C j, ‖1 - gapPhase (gridArg U b + gridArg q a - τ*y)‖ < 1 / (2 * (R : ℝ))

def gapError (N p U : ℕ) (H : ℝ) (x : I → ℝ) (C : J → Finset ℝ) (w : J → I → ℝ)
    (j : J) : ℝ :=
  (∑ i ∈ missed H x (fun _ => C j), w j i) +
    ((U : ℝ) / N * (1/4)^(2*(p-1))) * ∑ i, w j i

theorem gap_error_nonneg {H : ℝ} {x : I → ℝ} {C : J → Finset ℝ}
    (hw : ∀ j i, 0 ≤ w j i) (j : J) : 0 ≤ gapError N p U H x C w j :=
  add_nonneg (Finset.sum_nonneg fun i _ => hw j i)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hw j i))

theorem gap_error_sum [Fintype J] (N p U : ℕ) (H : ℝ) (x : I → ℝ) (C : J → Finset ℝ)
    (hs : ∑ j, ∑ i, w j i = 1) :
    ∑ j, gapError N p U H x C w j =
      (∑ j, ∑ i ∈ missed H x (fun _ => C j), w j i) +
      (U : ℝ) / N * (1/4)^(2*(p-1)) := by
  simp only [gapError, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_one]

theorem gap_bad_point (hR : 0 < R) (τ : ℝ) (C : J → Finset ℝ) (j : J) (b : Fin U) :
    ((gapBad q U R τ C j b).card : ℝ) ≤
      ∑ a : Fin q, ∑ y ∈ C j, 4 * gapSmooth R 1 (gridArg U b + gridArg q a - τ*y) := by
  have hnn (a : Fin q) (y : ℝ) :
      0 ≤ 4 * gapSmooth R 1 (gridArg U b + gridArg q a - τ*y) := by
    unfold gapSmooth
    positivity
  calc
    _ = ∑ _a ∈ gapBad q U R τ C j b, (1:ℝ) := by simp
    _ ≤ ∑ a ∈ gapBad q U R τ C j b, ∑ y ∈ C j,
        4 * gapSmooth R 1 (gridArg U b + gridArg q a - τ*y) := by
      refine Finset.sum_le_sum ?_
      intro a ha
      obtain ⟨y,hy,h⟩ := (Finset.mem_filter.mp ha).2
      refine le_trans ?_ (Finset.single_le_sum (fun z _ => hnn a z) hy)
      have hr : 0 < (R : ℝ) := by exact_mod_cast hR
      have hd := gap_dirichlet_near hR (h.le.trans
        (div_le_div_of_nonneg_left (by norm_num) hr (by linarith)))
      unfold gapSmooth
      rw [mul_one]
      nlinarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => Finset.sum_nonneg fun y _ => hnn a y)

end QuantumCommon
