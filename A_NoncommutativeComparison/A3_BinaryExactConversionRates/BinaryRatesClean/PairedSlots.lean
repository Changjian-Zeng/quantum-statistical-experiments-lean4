import TraceCharacter

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {g : Packet L → ℝ} {v : L → ℝ}

theorem paired_slots (X Y : Packet L) {α : Type} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    ∃ U : Matrix (words (X.prod Y) α).D ((words X α).prod (words Y α)).D ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Links (words (X.prod Y) α) ((words X α).prod (words Y α)) U ∧
      U * (show Sq ((words X α).prod (words Y α)).D from slotRep X α π ⊗ₖ slotRep Y α π) =
        slotRep (X.prod Y) α π * U := by
  let p : (α → X.D × Y.D) ≃ (α → X.D) × (α → Y.D) :=
    { toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      invFun := fun y i => (y.1 i, y.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨permute p, permute_iso p, permute_coiso p, ?_, ?_⟩
  · intro j
    let A : Sq (α → X.D × Y.D) := (words (X.prod Y) α).val j
    let B : Sq ((α → X.D) × (α → Y.D)) := ((words X α).prod (words Y α)).val j
    have eq : B.submatrix p p = A := by
      ext x y : 1
      change (∏ i, X.val j (x i).1 (y i).1) * (∏ i, Y.val j (x i).2 (y i).2) =
        ∏ i, X.val j (x i).1 (y i).1 * Y.val j (x i).2 (y i).2
      rw [Finset.prod_mul_distrib]
    have he : permute p * B * (permute p)ᴴ = A := by rw [permute_sandwich, eq]
    change permute p * B = A * permute p
    calc
      _ = permute p * B * (permute p)ᴴ * permute p := by
        rw [Matrix.mul_assoc _ (permute p)ᴴ, permute_iso, Matrix.mul_one]
      _ = _ := by rw [he]
  · let a := slotPerm X π
    let b := slotPerm Y π
    let c : Equiv.Perm (α → X.D × Y.D) := slotPerm (X.prod Y) π
    have eq : permute a ⊗ₖ permute b = permute (Equiv.prodCongr a b) := by
      change _ = (1 : Sq ((α → X.D) × (α → Y.D))).submatrix (Equiv.prodCongr a b) id
      rw [← one_kronecker_one]
      rfl
    change permute p * (permute a ⊗ₖ permute b) = permute c * permute p
    rw [eq, permute_mul, permute_mul]
    rfl

theorem paired_evaluate [Fintype L] (r : Ordinary v g) (X Y : Packet L)
    {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    evaluate r (words (X.prod Y) α) (slotRep (X.prod Y) α π) =
      evaluate r (words X α) (slotRep X α π) * evaluate r (words Y α) (slotRep Y α π) := by
  obtain ⟨U,i,j,t,b⟩ := paired_slots X Y π
  rw [evaluate_move r i j t b, evaluate_product r (slot_links X π) (slot_links Y π)]

end TraceStates

#print axioms TraceStates.paired_slots
#print axioms TraceStates.paired_evaluate
