import SlotAction

noncomputable section
namespace TraceStates
open JointGrid Matrix QCert
set_option maxHeartbeats 1600000

variable {L : Type}

theorem word_move (X : Packet L) {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {π : Equiv.Perm α} {σ : Equiv.Perm β}
    (h : ∀ i, e (π i) = σ (e i)) :
    ∃ U : Matrix (words X α).D (words X β).D ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Links (words X α) (words X β) U ∧
      U * slotRep X β σ = slotRep X α π * U := by
  let p := Equiv.arrowCongr e (Equiv.refl X.D)
  refine ⟨permute p, permute_iso p, permute_coiso p, ?_, ?_⟩
  · intro j
    let A : Sq (α → X.D) := (words X α).val j
    let B : Sq (β → X.D) := (words X β).val j
    have eq : B.submatrix p p = A := by
      ext x y : 1
      exact e.symm.prod_comp (fun i => X.val j (x i) (y i))
    have he : permute p * B * (permute p)ᴴ = A := by rw [permute_sandwich, eq]
    change permute p * B = A * permute p
    calc
      _ = permute p * B * (permute p)ᴴ * permute p := by
        rw [Matrix.mul_assoc _ (permute p)ᴴ, permute_iso, Matrix.mul_one]
      _ = _ := by rw [he]
  · have comm (x : α → X.D) : slotPerm X σ (p x) = p (slotPerm X π x) := by
      funext j
      change x (e.symm (σ j)) = x (π (e.symm j))
      apply congrArg x
      apply e.injective
      rw [h, e.apply_symm_apply, e.apply_symm_apply]
    change permute p * permute (slotPerm X σ) = permute (slotPerm X π) * permute p
    rw [permute_mul, permute_mul]
    ext x y : 1
    change (1 : Sq (β → X.D)) (slotPerm X σ (p x)) y =
      (1 : Sq (β → X.D)) (p (slotPerm X π x)) y
    rw [comm]

end TraceStates
#print axioms TraceStates.word_move
