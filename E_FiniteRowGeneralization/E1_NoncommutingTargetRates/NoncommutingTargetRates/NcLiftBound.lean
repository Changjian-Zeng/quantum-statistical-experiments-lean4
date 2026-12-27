import NcLiftGrid

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

omit [Fintype U] in
theorem single_entry (x y i j : U) : ‖(single x y (1:ℂ)) i j‖ ≤ 1 := by
  simp only [Matrix.single_apply]
  split <;> simp

theorem grid_unit (a b : U × U) (A : Sq U) :
    GridMap (single a b 1) A = A b.1 b.2 • single a.1 a.2 1 := by
  ext i j
  rw [grid_apply]
  simp only [Matrix.single_apply,ite_mul,one_mul,zero_mul,Matrix.smul_apply,smul_eq_mul]
  rw [sum_eq_single b]
  · simp [Prod.ext_iff,eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] in
theorem inset_bound {A : Sq U} (h : ∀ i j, ‖A i j‖ ≤ 1) (x y : U ⊕ Q) :
    ‖Inset Q A x y‖ ≤ 1 := by
  cases x <;> cases y <;> simp [h]

omit [Fintype U] in
theorem pull_unit (h : U) (i j : U ⊕ Q) (a b : U) :
    ‖PullU h (single i j 1) a b‖ ≤ 1 := by
  have h0 (i j : U ⊕ Q) :
      ((single i j (1:ℂ)).submatrix Sum.inr Sum.inr : Sq Q).trace =
        ∑ q : Q, if i = Sum.inr q ∧ j = Sum.inr q then (1:ℂ) else 0 := by
    simp [trace,Matrix.diag,Matrix.single_apply]
  dsimp only
  rw [h0]
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [Matrix.single_apply] using single_entry i j a b
    | inr j => simp
  | inr i =>
    cases j with
    | inl j => simp
    | inr j =>
      by_cases he : j = i
      · subst j
        simpa [Matrix.single_apply] using single_entry h h a b
      · simp [ite_and,he]

theorem pair_le_unit {x y : ℝ} (hx : x ≤ 1) (hp : 0 ≤ y) (hy : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_left hp hx).trans hy

theorem grid_unit_trace (h : U) (a b : U × U) :
    ‖(GridMap (single a b 1) (MixU U)).trace‖ ≤ 1 := by
  let _ : Nonempty U := ⟨h⟩
  have hc : (1:ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have ht : ‖(single a.1 a.2 (1:ℂ)).trace‖ ≤ 1 := by
    by_cases he : a.1 = a.2
    · simp [he]
    · simp [trace_single_eq_of_ne _ _ _ he]
  rw [grid_unit,trace_smul,smul_eq_mul,norm_mul]
  refine pair_le_unit ?_ (by positivity) ht
  dsimp only
  rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply pair_le_unit (inv_le_one_of_one_le₀ hc) (by positivity)
  simp only [Matrix.one_apply]
  split <;> simp

theorem lift_slot_bound (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (a b : U × U) (i j : (U ⊕ Q) × (U ⊕ Q)) :
    ‖LiftSlot Q h (single a b 1) i j‖ ≤ 5 := by
  let A := single j.1 j.2 (1 : ℂ)
  have h1 := pull_unit h j.1 j.2
  have h2 := grid_unit_trace h a b
  have h3 : ∀ x y, ‖GridMap (single a b 1) (PullU h A) x y‖ ≤ 1 := by
    intro x y
    rw [grid_unit,Matrix.smul_apply,smul_eq_mul,norm_mul]
    exact pair_le_unit (h1 _ _) (by positivity) (single_entry _ _ _ _)
  rw [lift_slot_apply,lift_grid_entry]
  dsimp only
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hd := (norm_sub_le (A i.1 i.2) (Inset Q (PullU h A) i.1 i.2)).trans
    (add_le_add (single_entry _ _ _ _) (inset_bound h1 _ _))
  exact (add_le_add (inset_bound h3 i.1 i.2)
    (mul_le_mul h2 hd (norm_nonneg _) zero_le_one)).trans (by norm_num)

end NoncommutingTargetRates
