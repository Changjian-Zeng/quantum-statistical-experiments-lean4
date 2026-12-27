import ChKrausSelected
import BlockDiagMemory.Basic

namespace ChebyshevSelector
open Matrix Finset BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ}

scoped notation "OccupTensor" =>
  (fun {D J : Type} [Fintype D] (B : D → Matrix J J ℂ) =>
    Matrix.of fun x y : D → J => ∏ j, B j (x j) (y j))

scoped notation "Occup" =>
  (fun {D J : Type} [Fintype D] [DecidableEq D] [DecidableEq J]
      (P : Matrix J J ℂ) (A : Finset D) =>
    OccupTensor (fun j : D => ite (j ∈ A) (1 - P) P))

scoped notation "OccupSum" =>
  (fun {D J : Type} [Fintype D] [DecidableEq D] [DecidableEq J]
      (P : Matrix J J ℂ) (f : Finset D → ℝ) =>
    ∑ A, (f A : ℂ) • Occup P A)

omit [DecidableEq J] in
theorem occup_tensor_mul (B C : D → Matrix J J ℂ) :
    OccupTensor B * OccupTensor C = OccupTensor (fun j => B j * C j) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype J] [DecidableEq D] [DecidableEq J] in
theorem occup_tensor_star (B : D → Matrix J J ℂ) :
    (OccupTensor B)ᴴ = OccupTensor (fun j => (B j)ᴴ) := by
  ext x y
  simp [star_prod]

omit [Fintype J] [DecidableEq D] in
theorem occup_tensor_one :
    OccupTensor (fun _ : D => (1 : Matrix J J ℂ)) = 1 := by
  ext x y
  simp only [Matrix.one_apply,Matrix.of_apply]
  by_cases he : x = y
  · subst y
    simp
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

omit [Fintype J] in
theorem occup_total (P : Matrix J J ℂ) :
    ∑ A : Finset D, Occup P A = 1 := by
  rw [← occup_tensor_one]
  ext x y
  have h := Finset.prod_add (fun j => (1 - P) (x j) (y j))
    (fun j => P (x j) (y j)) univ
  simp only [Matrix.sub_apply,sub_add_cancel,powerset_univ] at h
  refine Eq.trans ?_ h.symm
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hi (j : D) : (if j ∈ A then 1 - P else P) (x j) (y j) =
      if j ∈ A then (1 - P) (x j) (y j) else P (x j) (y j) := by
    split <;> rfl
  simp only [Matrix.of_apply,hi]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]
  simp only [Matrix.sub_apply]

omit [Fintype J] in
theorem occup_star (hp : Pᴴ = P) (A : Finset D) : (Occup P A)ᴴ = Occup P A := by
  dsimp only
  rw [occup_tensor_star]
  simp only [apply_ite (fun M : Matrix J J ℂ => Mᴴ),conjTranspose_sub,conjTranspose_one,hp]

theorem occup_mul (hp : P*P = P) (A B : Finset D) :
    Occup P A * Occup P B = if A = B then Occup P A else 0 := by
  dsimp only
  rw [occup_tensor_mul]
  by_cases he : A = B
  · subst B
    rw [ite_eq_left rfl]
    congr 1
    funext j
    by_cases h : j ∈ A <;> simp [h,Matrix.sub_mul,Matrix.mul_sub,hp]
  rw [ite_eq_right he]
  have hh : ∃ j, ¬ (j ∈ A ↔ j ∈ B) := by
    by_contra! h
    exact he (Finset.ext h)
  obtain ⟨j,hj⟩ := hh
  ext x y
  rw [Matrix.zero_apply]
  apply Finset.prod_eq_zero (mem_univ j)
  have hm : (if j ∈ A then 1 - P else P) * (if j ∈ B then 1 - P else P) = 0 := by
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
      simp_all [Matrix.sub_mul,Matrix.mul_sub]
  simp only [hm,Matrix.zero_apply]

end ChebyshevSelector
