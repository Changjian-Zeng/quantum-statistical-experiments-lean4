import NxLowCodeMode

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
local notation "R" => Register m l Q
local notation "Sp" => Sparse m l U Q


omit [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] in
theorem low_code_inside (u : U) (x y : W) (hy : (sparseMask y).card ≤ l) :
    x = (manyIn Q (sparseEncode u (⟨y,hy⟩ : Sp))).1 ↔
      (∀ j ∉ sparseMask y, x j = y j) ∧
      (fun _ : ↥(sparseMask y) => (Sum.inl u : U ⊕ Q)) = fun j => x j.val := by
  let f := fun j => (Sum.inl (Sum.elim id (fun _ => u) (y j)) : U ⊕ Q)
  change x = f ↔ _
  have h1 (j) (hj : j ∈ sparseMask y) : f j = Sum.inl u := by
    cases he : y j <;> simp [sparseMask_mem,f,he] at hj ⊢
  have h2 (j) (hj : j ∉ sparseMask y) : f j = y j := by
    cases he : y j <;> simp [sparseMask_mem,f,he] at hj ⊢
  constructor
  · rintro rfl
    exact ⟨h2,funext fun j => (h1 j.val j.property).symm⟩
  rintro ⟨h,h'⟩
  funext j
  by_cases hj : j ∈ sparseMask y
  · exact (congrFun h' ⟨j,hj⟩).symm.trans (h1 j hj).symm
  exact (h j hj).trans (h2 j hj).symm

omit [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] in
theorem low_code_outside (u : U) (y : W) (hy : (sparseMask y).card ≤ l)
    (z : ↥(sparseMask y) → Q) :
    (⟨⟨sparseMask y,hy⟩,z⟩ : R) = (manyIn Q (sparseEncode u (⟨y,hy⟩ : Sp))).2 ↔
      (fun j => (Sum.inr (z j) : U ⊕ Q)) = fun j => y j.val := by
  let v := fun j : ↥(sparseMask y) =>
    (y j.val).getRight ((sparseMask_mem y j.val).mp j.property)
  have he (j : ↥(sparseMask y)) : Sum.inr (v j) = y j.val := by
    have hv (a : U ⊕ Q) (ha : a.isRight = true) : Sum.inr (a.getRight ha) = a := by
      cases a <;> simp_all
    exact hv _ _
  change (⟨⟨sparseMask y,hy⟩,z⟩ : R) = ⟨⟨sparseMask y,hy⟩,v⟩ ↔ _
  simp only [Sigma.mk.inj_iff,heq_eq_eq,eq_self,true_and]
  constructor
  · rintro rfl
    exact funext he
  intro h
  exact funext fun j => Sum.inr.inj ((congrFun h j).trans (he j).symm)

omit [Fintype U] [Fintype Q] in
theorem low_code_pick (u : U) (x y : W) (hy : (sparseMask y).card ≤ l)
    (z : ↥(sparseMask y) → Q) :
    LowPick u (sparseMask y) z x y =
      if (x,(⟨⟨sparseMask y,hy⟩,z⟩ : R)) = manyIn Q (sparseEncode u (⟨y,hy⟩ : Sp))
        then 1 else 0 := by
  rw [low_pick_slot]
  simp only [slotEmbed,of_apply,Matrix.single_apply,Prod.ext_iff,
    low_code_inside u x y hy,low_code_outside u y hy z]
  split_ifs <;> first | rfl | tauto

end NoncommutingTargetRates
