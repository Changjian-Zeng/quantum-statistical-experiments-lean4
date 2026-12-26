import SlotAction

noncomputable section
namespace TraceStates
open JointGrid Matrix QCert
open scoped Kronecker
set_option maxHeartbeats 1600000

variable {L : Type}

theorem word_product (X : Packet L) {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (π : Equiv.Perm α) (σ : Equiv.Perm β) :
    ∃ U : Matrix (words X (α ⊕ β)).D ((words X α).prod (words X β)).D ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Links (words X (α ⊕ β)) ((words X α).prod (words X β)) U ∧
      U * (show Sq ((words X α).prod (words X β)).D from slotRep X α π ⊗ₖ slotRep X β σ) =
        slotRep X (α ⊕ β) (Equiv.Perm.sumCongr π σ) * U := by
  let p := Equiv.sumArrowEquivProdArrow α β X.D
  refine ⟨permute p, permute_iso p, permute_coiso p, ?_, ?_⟩
  · intro j
    let A : Sq (α ⊕ β → X.D) := (words X (α ⊕ β)).val j
    let B : Sq ((α → X.D) × (β → X.D)) := ((words X α).prod (words X β)).val j
    have eq : B.submatrix p p = A := by
      ext x y : 1
      exact (Fintype.prod_sum_type (fun i => X.val j (x i) (y i))).symm
    have he : permute p * B * (permute p)ᴴ = A := by rw [permute_sandwich, eq]
    change permute p * B = A * permute p
    calc
      _ = permute p * B * (permute p)ᴴ * permute p := by
        rw [Matrix.mul_assoc _ (permute p)ᴴ, permute_iso, Matrix.mul_one]
      _ = _ := by rw [he]
  · let a := slotPerm X π
    let b := slotPerm X σ
    let c := slotPerm X (Equiv.Perm.sumCongr π σ)
    have eq : permute a ⊗ₖ permute b = permute (Equiv.prodCongr a b) := by
      change _ = (1 : Sq ((α → X.D) × (β → X.D))).submatrix (Equiv.prodCongr a b) id
      rw [← one_kronecker_one]
      rfl
    change permute p * (permute a ⊗ₖ permute b) = permute c * permute p
    rw [eq, permute_mul, permute_mul]
    rfl

end TraceStates
#print axioms TraceStates.word_product
