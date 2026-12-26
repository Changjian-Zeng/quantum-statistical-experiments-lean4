import OrbitTensorAction

noncomputable section
namespace LieMemory
open Matrix Module
variable {d m : ℕ} {X : Space d}

private theorem site_sum_nil (h : X*X = 0) (s : Finset (Fin m)) :
    (∑ i ∈ s, siteMatrix i X)^(s.card + 1) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have comm : Commute (siteMatrix i X) (∑ j ∈ s, siteMatrix j X) :=
      Commute.sum_right _ _ _ fun j hj => tensor_site_commute (i := i) (j := j)
        (fun e => hi (e.symm ▸ hj)) X X
    have sq : (siteMatrix i X)^2 = 0 := by
      rw [pow_two,← site_product,h,map_zero]
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,comm.add_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : 2 ≤ j
    · rw [pow_eq_zero_of_le hj sq,zero_mul,zero_mul]
    · have hle : s.card + 1 ≤ s.card + 1 + 1 - j := by omega
      rw [pow_eq_zero_of_le hle ih,mul_zero,zero_mul]

theorem tensor_nil (h : X*X = 0) : (tensorAction m X)^(m+1) = 0 := by
  have hp (n : ℕ) : (tensorAction m X)^n = toEuclideanLin ((tensorMatrix m X)^n) := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [pow_succ,pow_succ,ih]
      exact (toLpLin_mul 2 2 2 _ _).symm
  have hs : (tensorMatrix m X)^(m+1) = 0 := by
    rw [tensor_expand]
    simpa only [Finset.card_univ,Fintype.card_fin] using site_sum_nil h (Finset.univ : Finset (Fin m))
  rw [hp,hs,map_zero]

theorem restricted_nil {P : Submodule ℂ (TensorVec d m)}
    (h : X*X = 0) (keep : ∀ x ∈ P, tensorAction m X x ∈ P) :
    ((tensorAction m X).restrict keep)^(m+1) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hp (n : ℕ) : ((((tensorAction m X).restrict keep)^n) x).val =
      ((tensorAction m X)^n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact congrArg (tensorAction m X) ih
  rw [hp,tensor_nil h]
  rfl

end LieMemory
