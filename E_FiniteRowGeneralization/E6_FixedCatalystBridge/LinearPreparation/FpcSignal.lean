import CbsBound

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I : Type} [Fintype I] [DecidableEq I]

theorem letter_tensor [DecidableEq T] (q : T → ℝ) (l : ℕ) :
    tensorPowerMat (diagonal (fun j => (q j : ℂ))) l =
    diagonal (fun x : Fin l → T => ((∏ t, q (x t) : ℝ) : ℂ)) := by
  ext x y
  rw [tensorPowerMat_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [diagonal_apply_ne _ h]
  obtain ⟨t,ht⟩ : ∃ t, x t ≠ y t := not_forall.mp (fun e => h (funext e))
  exact Finset.prod_eq_zero (Finset.mem_univ t) (diagonal_apply_ne _ ht)

variable [Fintype T] [Nonempty T] [DecidableEq T] {X : T → Sq I}

/-- A fixed finite block with a classical label of low overlap. -/
theorem signal_block (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) :
    ∃ (q : T → T → ℝ) (t : ℕ), 0 < t ∧
      (∀ i j, 0 < q i j) ∧ (∀ i, ∑ j, q i j = 1) ∧
      (∀ i j, i ≠ j → ∀ a, q i a * q j a ≤ (1 / (2 * (Fintype.card T : ℝ))) ^ 2) ∧
      Exact (fun i => tensorPowerMat (X i) t) (fun i => diagonal (fun j => (q i j : ℂ))) := by
  let H : ℝ := Fintype.card T
  have hH : 1 ≤ H := by
    unfold H
    exact_mod_cast (show 1 ≤ Fintype.card T from Fintype.card_pos)
  have hp : 0 < H := by linarith
  let r := (1 / (2 * H)) ^ 2
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 ≤ 1 - H * r := by
    unfold r
    field_simp
    nlinarith
  let q := fun i j : T => (if i = j then 1 - H * r else 0) + r
  have hq (i j : T) : 0 < q i j := by
    unfold q
    split <;> linarith
  have hs (i : T) : ∑ j, q i j = 1 := by
    simp only [q,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact sub_add_cancel _ _
  have hu (i j : T) : q i j ≤ 1 := by
    exact (Finset.single_le_sum (f := q i) (fun a _ => (hq i a).le)
      (Finset.mem_univ j)).trans_eq (hs i)
  have hf (i : T) : IsFaithfulState (diagonal fun j => (q i j : ℂ)) := by
    refine ⟨posDef_diagonal_iff.mpr fun j => Complex.pos_iff.mpr ⟨hq i j,rfl⟩,?_⟩
    rw [trace_diagonal, ← Complex.ofReal_sum, hs, Complex.ofReal_one]
  obtain ⟨t,ht,h⟩ := classify_auxiliary hx hi hf
  refine ⟨q,t,ht,hq,hs,?_,h⟩
  intro i j hij a
  by_cases he : i = a
  · have hj : j ≠ a := fun e => hij (he.trans e.symm)
    have e : q j a = r := by simp [q,hj]
    rw [e]
    exact mul_le_of_le_one_left hr.le (hu i a)
  have e : q i a = r := by simp [q,he]
  rw [e]
  exact mul_le_of_le_one_right hr.le (hu j a)

end LinearPreparation
