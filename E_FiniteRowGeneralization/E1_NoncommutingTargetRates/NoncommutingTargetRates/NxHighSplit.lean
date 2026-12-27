import NxHighBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}

structure HighSplit (S : Finset (Fin m)) (s n : ℕ) where
  e : Fin s ⊕ Fin n ≃ Fin m
  left : ∀ i, e (.inl i) ∈ S
  right : ∀ j, e (.inr j) ∉ S

variable {S : Finset (Fin m)}

theorem high_split (S : Finset (Fin m)) (hs : S.card = s) (hn : m-s = n) :
    Nonempty (HighSplit S s n) := by
  have hc : Sᶜ.card = n := by rw [card_compl,Fintype.card_fin,hs,hn]
  let a := (S.orderIsoOfFin hs).toEquiv
  let b : Fin n ≃ {j : Fin m // j ∉ S} := (Sᶜ.orderIsoOfFin hc).toEquiv.trans
    (Equiv.subtypeEquivRight (fun _ => mem_compl))
  let e := (Equiv.sumCongr a b).trans (Equiv.sumCompl (fun i => i ∈ S))
  exact ⟨e,fun i => (a i).property,fun j => (b j).property⟩

def HighSplit.word (u : HighSplit S s n) (D : Type) :
    (Fin m → D) ≃ (Fin s → D) × (Fin n → D) :=
  (Equiv.arrowCongr u.e.symm (Equiv.refl D)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def HighSplit.sel (u : HighSplit S s n) : Fin s ↪ Fin m :=
  ⟨fun i => u.e (.inl i),u.e.injective.comp Sum.inl_injective⟩

def HighSplit.rest (u : HighSplit S s n) : Fin n ↪ Fin m :=
  ⟨fun i => u.e (.inr i),u.e.injective.comp Sum.inr_injective⟩

theorem HighSplit.reach (u : HighSplit S s n) (j : Fin m) (hj : j ∈ S) :
    ∃ i, u.sel i = j := by
  obtain ⟨i,rfl⟩ := u.e.surjective j
  cases i with
  | inl i => exact ⟨i,rfl⟩
  | inr i => exact (u.right i hj).elim

theorem HighSplit.other (u : HighSplit S s n) (j : Fin m) (hj : j ∉ S) :
    ∃ i, u.rest i = j := by
  obtain ⟨i,rfl⟩ := u.e.surjective j
  cases i with
  | inl i => exact (hj (u.left i)).elim
  | inr i => exact ⟨i,rfl⟩

omit [Fintype D] [DecidableEq D] in
theorem HighSplit.tensor (u : HighSplit S s n) (M : Fin m → Sq D) :
    SlotTensor M = (SlotTensor (M ∘ u.sel) ⊗ₖ SlotTensor (M ∘ u.rest)).submatrix
      (u.word D) (u.word D) := by
  ext x y
  change (∏ i, M i (x i) (y i)) = _
  rw [← Equiv.prod_comp u.e (fun i => M i (x i) (y i)),Fintype.prod_sum_type]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem HighSplit.tens (u : HighSplit S s n) (M : Sq D) :
    Tens m M = (Tens s M ⊗ₖ Tens n M).submatrix (u.word D) (u.word D) :=
  u.tensor (fun _ => M)

end NoncommutingTargetRates
