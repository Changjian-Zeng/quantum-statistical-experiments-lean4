import SplitData

noncomputable section
namespace TraceStates
open JointGrid Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

variable {L α : Type}

def words (X : Packet L) (α : Type) [Fintype α] [DecidableEq α] : Packet L where
  D := α → X.D
  val := fun j => Matrix.of fun x y => ∏ i, X.val j (x i) (y i)
  hp := by
    intro j
    let e := Fintype.equivFin α
    let p := Equiv.arrowCongr e (Equiv.refl X.D)
    have eq : (tensorPowerMat (X.val j) (Fintype.card α)).submatrix p p =
        Matrix.of (fun x y : α → X.D => ∏ i, X.val j (x i) (y i)) := by
      ext x y : 1
      exact e.symm.prod_comp (fun i => X.val j (x i) (y i))
    rw [← eq]
    exact (tensorPowerMat_posDef (X.hp j) _).submatrix p.injective

def slotPerm (X : Packet L) (π : Equiv.Perm α) : Equiv.Perm (α → X.D) :=
  Equiv.arrowCongr π.symm (Equiv.refl X.D)

def slotRep (X : Packet L) (α : Type) [Fintype α] [DecidableEq α] :
    Equiv.Perm α →* Sq (words X α).D where
  toFun π := permute (slotPerm X π)
  map_one' := by
    change permute (slotPerm X 1) = (1 : Sq (α → X.D))
    rfl
  map_mul' π ρ := by
    change permute (slotPerm X (π * ρ)) = permute (slotPerm X π) * permute (slotPerm X ρ)
    rw [permute_mul]
    rfl

variable [Fintype α] [DecidableEq α]

theorem slot_iso (X : Packet L) (π : Equiv.Perm α) :
    (slotRep X α π)ᴴ * slotRep X α π = 1 :=
  permute_iso (slotPerm X π)

theorem slot_links (X : Packet L) (π : Equiv.Perm α) :
    Links (words X α) (words X α) (slotRep X α π) := by
  intro j
  let p := slotPerm X π
  let A : Sq (α → X.D) := (words X α).val j
  have eq : A.submatrix p p = A := by
    ext x y : 1
    exact Equiv.prod_comp π (fun i => X.val j (x i) (y i))
  have h : permute p * A * (permute p)ᴴ = A := by rw [permute_sandwich, eq]
  change permute p * A = A * permute p
  calc
    _ = permute p * A * (permute p)ᴴ * permute p := by
      rw [Matrix.mul_assoc _ (permute p)ᴴ, permute_iso, Matrix.mul_one]
    _ = _ := by rw [h]

end TraceStates
#print axioms TraceStates.words
#print axioms TraceStates.slotPerm
#print axioms TraceStates.slotRep
#print axioms TraceStates.slot_iso
#print axioms TraceStates.slot_links
