import NcDimDual

namespace NoncommutingTargetRates
open Finset Matrix
variable {m g : ℕ} {D I O : Type} [DecidableEq D]

scoped notation "DimEntry" => (fun {m : ℕ} {D I O : Type}
    (A : Super m D I O) (o : O × O) (i : I × I) (z : Fin m → SlotPair D) =>
  A (fun j => Prod.fst (z j),o) (fun j => Prod.snd (z j),i))

scoped notation "DimTransform" => (fun {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (a : D) (w : Fin m → Letter D) (F : (Fin m → SlotPair D) → ℂ) =>
  ∑ z, F z * ∏ j, DimDual a (w j) (z j))

scoped notation "DimCoeff" => (fun {m : ℕ} {D I O : Type} [Fintype D] [DecidableEq D]
    (a : D) (A : Super m D I O) (p : Atom m D I O) =>
  DimTransform a (Prod.fst p) (DimEntry A (Prod.fst (Prod.snd p)) (Prod.snd (Prod.snd p))))

variable [Fintype D]

theorem dim_transform_norm (a : D) (w : Fin m → Letter D) (F : (Fin m → SlotPair D) → ℂ)
    (hf : ∀ z, ‖F z‖ ≤ 1) : ‖DimTransform a w F‖ ≤ (2:ℝ)^(dimSupport w).card := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (dual_norm_prod a w))
  refine sum_le_sum fun z _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf z)

theorem dim_basis_unit (a : D) (z x : Fin m → SlotPair D) :
    (∑ w : Fin m → Letter D,
      (∏ j, DimDual a (w j) (z j)) * ∏ j, LetterMat (w j) (x j).1 (x j).2) =
        if z = x then 1 else 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (l : Letter D) =>
    DimDual a l (z j) * LetterMat l (x j).1 (x j).2)]
  simp only [dual_sum]
  by_cases h : z = x
  · subst x; simp
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem dim_transform_sum (a : D) (F : (Fin m → SlotPair D) → ℂ) (x : Fin m → SlotPair D) :
    ∑ w : Fin m → Letter D,
      DimTransform a w F * (∏ j, LetterMat (w j) (x j).1 (x j).2) = F x := by
  dsimp only
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,dim_basis_unit,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

variable [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

theorem dim_decomp (a : D) (A : Super m D I O) :
    ∑ p : Atom m D I O, DimCoeff a A p • AtomMat p = A := by
  ext x y
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  have h (o : O × O) (i : I × I) : Matrix.single o i (1:ℂ) x.2 y.2 =
      if (o,i) = (x.2,y.2) then 1 else 0 := by
    simp [Matrix.single_apply,Prod.ext_iff]
  simp only [Matrix.smul_apply,Matrix.of_apply,h,Prod.mk.eta,smul_eq_mul,ite_mul,
    one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact dim_transform_sum a (DimEntry A x.2 y.2) (fun j => (x.1 j,y.1 j))

end NoncommutingTargetRates
