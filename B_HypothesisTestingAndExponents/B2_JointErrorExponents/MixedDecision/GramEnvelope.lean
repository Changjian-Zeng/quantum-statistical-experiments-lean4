import MomentTable
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [LinearOrder I] {d : ℕ}
    {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i))
    {w : I → ℝ} {t : ℝ}

def powerCell (s : I → I → ℝ) (p q : I × Fin d) :=
  if p.1 = q.1 then (0:ℝ) else
    (hx p.1).1.isHermitian.eigenvalues p.2 ^ s p.1 q.1 *
    (hx q.1).1.isHermitian.eigenvalues q.2 ^ (1 - s p.1 q.1) *
    ‖((rowBasis hx p.1)ᴴ * rowBasis hx q.1) p.2 q.2‖^2

omit [Fintype I] in
theorem powerCell_nonneg (s : I → I → ℝ) (p q : I × Fin d) :
    0 ≤ powerCell hx s p q := by
  unfold powerCell
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg
    (Real.rpow_nonneg ((hx _).1.eigenvalues_nonneg _) _)
    (Real.rpow_nonneg ((hx _).1.eigenvalues_nonneg _) _)) (sq_nonneg _)

theorem gram_cell_bound (hw : prior w) (ht : 0 < t)
    {s : I → I → ℝ} (hs : ∀ i j, i ≠ j → s i j ∈ Set.Ioo (0:ℝ) 1)
    (a b : Above (rowLevels hx w) t) :
    gramTerm (retainedGram hx w t) (sourceMass (rowLevels hx w) t) a b ≤
      powerCell hx s a.val b.val := by
  have hG := source_grouped (basis_normal hx) (rowLevels hx w) t
  by_cases eq : a.val.1 = b.val.1
  · have h : retainedGram hx w t a b = (1 : Mat (Above (rowLevels hx w) t)) a b :=
      hG a b eq
    simp [gramTerm,cross,h,powerCell,eq]
  have ne : a ≠ b := fun h => eq (by rw [h])
  have e : cross (retainedGram hx w t) a b =
      ‖((rowBasis hx a.val.1)ᴴ * rowBasis hx b.val.1) a.val.2 b.val.2‖ := by
    rw [cross,Matrix.sub_apply,Matrix.one_apply_ne ne,sub_zero]
    rfl
  have bound (p : Above (rowLevels hx w) t) :
      sourceMass (rowLevels hx w) t p ≤ (hx p.val.1).1.isHermitian.eigenvalues p.val.2 :=
    mul_le_of_le_one_left ((hx _).1.eigenvalues_nonneg _) (prior_at_most_one hw _)
  rw [gramTerm,powerCell,ite_eq_right eq,e]
  exact mul_le_mul_of_nonneg_right (harmonic_comparison (ht.trans_le a.property)
    (ht.trans_le b.property) (bound a) (bound b) (hs _ _ eq).1 (hs _ _ eq).2) (sq_nonneg _)

theorem full_table_bound {R : ℝ} (hR : 0 ≤ R) {s : I → I → ℝ}
    (hs : ∀ i j, i ≠ j → s i j ∈ Set.Ioo (0:ℝ) 1)
    (hm : ∀ i j, i ≠ j → firstPower (X i) (X j) (s i j) ≤ R) :
    (∑ a, ∑ b, powerCell hx s a b) ≤ (Fintype.card I : ℝ)^2 * R := by
  have row (i j : I) :
      (∑ a, ∑ b, powerCell hx s (i,a) (j,b)) ≤ R := by
    by_cases h : i = j
    · simpa [powerCell,h] using hR
    have e := hm i j h
    rw [first_table hx i j (hs i j h).1 (hs i j h).2] at e
    simpa only [powerCell,ite_eq_right h] using e
  simp only [Fintype.sum_prod_type]
  rw [sq,mul_assoc]
  have u (i : I) : (∑ a, ∑ j, ∑ b, powerCell hx s (i,a) (j,b)) ≤
      (Fintype.card I : ℝ) * R := by
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ => row i j
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => u i

theorem retained_moment_bound (hw : prior w) (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i j, i ≠ j → ∃ s ∈ Set.Ioo (0:ℝ) 1, firstPower (X i) (X j) s ≤ R) :
    gramSum (retainedGram hx w t) (sourceMass (rowLevels hx w) t) ≤
      (Fintype.card I : ℝ)^2 * R := by
  classical
  have a (i j : I) : ∃ s, i ≠ j → s ∈ Set.Ioo (0:ℝ) 1 ∧ firstPower (X i) (X j) s ≤ R := by
    by_cases e : i = j
    · exact ⟨0,fun u => False.elim (u e)⟩
    obtain ⟨s,p,q⟩ := h i j e
    exact ⟨s,fun _ => ⟨p,q⟩⟩
  choose s hs using a
  have sel := fun i j e => (hs i j e).1
  have up := full_table_bound hx hR sel (fun i j e => (hs i j e).2)
  let J := fun p : I × Fin d => t ≤ rowLevels hx w p.1 p.2
  have bb := above_sum_le J (fun p => ∑ q, powerCell hx s p q)
    (fun p => Finset.sum_nonneg fun q _ => powerCell_nonneg hx s p q)
  rw [gramSum,Fintype.sum_prod_type,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (Fintype.card I:ℝ)^2 * R)
    (by norm_num : (1:ℝ)≤2))
  refine le_trans ?_ (bb.trans up)
  refine Finset.sum_le_sum fun p _ => le_trans ?_
    (above_sum_le J (powerCell hx s p.val) (powerCell_nonneg hx s p.val))
  exact Finset.sum_le_sum fun q _ => gram_cell_bound hx hw ht sel p q

end MultipleDecisions
