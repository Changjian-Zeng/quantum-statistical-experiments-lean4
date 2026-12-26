import VectorConclusion

noncomputable section
namespace TargetForms
set_option maxHeartbeats 700000

theorem weight_margins {L : Type} [Fintype L] (p : L → ℝ) (hs : ∑ i, p i = 1)
    (l : L × L → ℝ) (hl : ∑ i, l i = 1)
    (u : ∀ t : L → ℝ, ∑ i, p i * t i = 0 → 0 ≤ ∑ i, l i * (t i.1 + t i.2)) :
    ∀ i, (∑ j, l (i,j)) + (∑ j, l (j,i)) = 2 * p i := by
  classical
  intro i
  let a : L → ℝ := fun j => if j = i then 1 else 0
  let t : L → ℝ := fun j => a j - p i
  have ht : ∑ j, p j * t j = 0 := by
    simp only [t,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    simp [a]
  have ht' : ∑ j, p j * (-t j) = 0 := by
    simp only [mul_neg,Finset.sum_neg_distrib,ht,neg_zero]
  have h := u (fun j => -t j) ht'
  simp only [← neg_add,mul_neg,Finset.sum_neg_distrib] at h
  have zero := le_antisymm (neg_nonneg.mp h) (u t ht)
  have row : (∑ j, l j * a j.1) = ∑ j, l (i,j) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [a]
  have col : (∑ j, l j * a j.2) = ∑ j, l (j,i) := by
    rw [Fintype.sum_prod_type]
    simp [a]
  simp only [t,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at zero
  rw [row,col,← Finset.sum_mul,hl,one_mul] at zero
  linarith

end TargetForms
#print axioms TargetForms.weight_margins