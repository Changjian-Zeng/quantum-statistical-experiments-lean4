import NcCostBase

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

theorem unit_join {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Fintype B] (a : A) (b b' : B) (c : C) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      Matrix.single a b (1:ℂ) * Matrix.single b' c (1:ℂ) = z • Matrix.single a c (1:ℂ) := by
  by_cases hb : b = b'
  · subst b'
    exact ⟨1,by simp,by simp [Matrix.single_mul_single_same]⟩
  exact ⟨0,by simp,by rw [Matrix.single_mul_single_of_ne _ _ _ _ hb,zero_smul]⟩

theorem letter_join [Fintype D] {M : ℝ} (h : 1 ≤ M) (a b : Letter D) :
    ∃ c : Letter D, ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      LetterMat a * LetterMat b = z • LetterMat c ∧
      LetterWeight M c ≤ LetterWeight M a * LetterWeight M b := by
  rcases a with u | ⟨i,j⟩
  · exact ⟨b,1,by simp,by simp,by simp⟩
  rcases b with u | ⟨k,l⟩
  · exact ⟨.inr (i,j),1,by simp,by simp,by simp⟩
  obtain ⟨z,hz,he⟩ := unit_join i j k l
  exact ⟨.inr (i,l),z,hz,he,le_mul_of_one_le_right (zero_le_one.trans h) h⟩

omit [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P] in
theorem tensor_multiply [Fintype D] [Fintype O]
    (A B : Fin m → Matrix (D × D) (D × D) ℂ)
    (R : Matrix (P × P) (O × O) ℂ) (S : Matrix (O × O) (I × I) ℂ) :
    SuperTensor A R * SuperTensor B S =
      SuperTensor (fun j => A j * B j) (R * S) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rw [sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [prod_mul_distrib]
  ring

omit [DecidableEq D] [DecidableEq I] [DecidableEq O] in
theorem tensor_scalars (A : Fin m → Matrix (D × D) (D × D) ℂ)
    (R : Matrix (O × O) (I × I) ℂ) (c : Fin m → ℂ) (z : ℂ) :
    SuperTensor (fun j => c j • A j) (z • R) =
      (z * ∏ j, c j) • SuperTensor A R := by
  ext x y
  simp only [of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]
  ring

theorem atom_join [Fintype D] [Fintype O] {M : ℝ} (h : 1 ≤ M)
    (a : Atom m D O P) (b : Atom m D I O) :
    ∃ d : Atom m D I P, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ AtomMat a * AtomMat b = z • AtomMat d ∧
      AtomWeight M d ≤ AtomWeight M a * AtomWeight M b := by
  choose c u hu he hw using fun i => letter_join h (a.1 i) (b.1 i)
  obtain ⟨z,hz,hr⟩ := unit_join a.2.1 a.2.2 b.2.1 b.2.2
  refine ⟨(c,a.2.1,b.2.2),z * ∏ i, u i,?_,?_,?_⟩
  · rw [norm_mul,norm_prod]
    have hh : ∏ i, ‖u i‖ ≤ 1 := by
      simpa only [prod_const_one] using prod_le_prod₀ (s := univ)
        (fun i _ => norm_nonneg (u i)) (fun i _ => hu i)
    exact (mul_le_of_le_one_right (norm_nonneg z) hh).trans hz
  · have hv := tensor_multiply (fun j => LetterMat (a.1 j)) (fun j => LetterMat (b.1 j))
      (Matrix.single a.2.1 a.2.2 1) (Matrix.single b.2.1 b.2.2 1)
    rw [hr,funext he] at hv
    exact hv.trans (tensor_scalars _ _ _ _)
  · simpa only [prod_mul_distrib] using prod_le_prod₀ (s := univ)
      (fun i _ => zero_le_one.trans (letter_weight_ge h (c i))) (fun i _ => hw i)

end NoncommutingTargetRates
