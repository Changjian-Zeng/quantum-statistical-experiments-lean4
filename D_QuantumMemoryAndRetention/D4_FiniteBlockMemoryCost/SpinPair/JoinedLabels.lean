import PairedTransfer
import FarCells

noncomputable section
namespace PairedDelivery
open InnerProductSpace Module ContinuousLinearMap GroupSampling GramPreparation
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1200000

variable {I J D H E : Type} [Fintype I] [Fintype J] [Fintype D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {F : Type} [Fintype F] {A : D → I → E} {B : D → J → E}
    {P : F → I → E} {Q : F → J → E} {r : ℝ}

omit [FiniteDimensional ℂ E] in
theorem add_side (ha : SideBound A r) (hp : SideBound P (1-r)) :
    SideBound (Sum.elim A P) 1 := by
  intro x
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (add_le_add (ha x) (hp x)).trans_eq (by ring)

omit [FiniteDimensional ℂ E] in
theorem add_output (A : D → I → E) (P : F → I → E) (w : I → ℝ) :
    columnOutput (Sum.elim A P) w = columnOutput A w + columnOutput P w := by
  simp only [columnOutput, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    smul_add, Finset.sum_add_distrib]

omit [Fintype I] [Fintype J] [Fintype D] [Fintype F] [FiniteDimensional ℂ E] in
theorem add_width {k : ℕ} (width : ∀ d, imageWidth (A d) (B d) ≤ k)
    (small : ∀ d, imageWidth (P d) (Q d) ≤ 2) (d : D ⊕ F) :
    imageWidth (Sum.elim A P d) (Sum.elim B Q d) ≤ max 2 k := by
  cases d with
  | inl d => exact (width d).trans (le_max_right _ _)
  | inr d => exact (small d).trans (le_max_left _ _)

def extra (a : I → E) (w m : I → ℝ) : E →L[ℂ] E :=
  ∑ i, (w i : ℂ) • ((m i : ℂ) • rankOne ℂ (a i) (a i))

omit [FiniteDimensional ℂ E] in
theorem added_le {a : I → E} {w m : I → ℝ} {T : E →L[ℂ] E}
    (out : ∀ i, ∑ d, rankOne ℂ (P d i) (P d i) = (m i : ℂ) • rankOne ℂ (a i) (a i))
    (h : columnOutput A w + extra a w m ≤ T) :
    columnOutput (Sum.elim A P) w ≤ T := by
  have hp : columnOutput P w = extra a w m := by
    unfold columnOutput extra
    simp_rw [out]
  rw [add_output, hp]
  exact h

end PairedDelivery
