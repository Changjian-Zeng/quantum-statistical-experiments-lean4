import ReverseProduct

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid CongruentForms PeakForms ExteriorPowers TraceStates BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type}

def reverseInput (X Y : Packet L) : Packet L :=
  packetOf (fun i => ((X.val i).map star) ⊗ₖ ((Y.val i)⁻¹ ⊗ₖ (1 : Sq Y.D)))
    (fun i => reverse_positive (X.hp i) (Y.hp i))

def Reflects (N M : ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L,
    N (reverseInput X Y) = ((M X).map star) ⊗ₖ ((M Y)⁻¹ ⊗ₖ (1 : Sq Y.D))

def conjInput (X : Packet L) : Packet L :=
  packetOf (fun i => (X.val i).map star) (by
    intro i
    change ((X.val i)ᴴ)ᵀ.PosDef
    rw [(X.hp i).1.eq]
    exact (X.hp i).transpose)

def invInput (X : Packet L) : Packet L :=
  packetOf (fun i => (X.val i)⁻¹) (fun i => (X.hp i).inv)

def unitInput (L D : Type) [Fintype D] [DecidableEq D] : Packet L :=
  packetOf (fun _ => (1 : Sq D)) (fun _ => Matrix.PosDef.one)

variable {N M : ∀ W : Packet L, Sq W.D}

theorem compatible_unit (n : Compatible N) (D : Type) [Fintype D] [DecidableEq D] :
    N (unitInput L D) = 1 := by
  let X := Packet.one L
  let Y := unitInput L D
  let A : Sq D := N Y
  change A = 1
  ext i j : 1
  let f := fun _ : Fin 0 → Unit => j
  let U := (1 : Sq D).submatrix (Equiv.refl D) f
  have iso : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv,
      Matrix.one_mul, submatrix_one f (Function.injective_of_subsingleton _)]
  have t : Links Y (X.tensor 0) U := by
    intro k
    change U * tensorPowerMat (1 : Sq Unit) 0 = (1 : Sq D) * U
    rw [tensor_zero, Matrix.one_mul, Matrix.mul_one]
  have e := compatible_frame n t iso
  rw [n.tensor] at e
  change U * tensorPowerMat (show Sq Unit from N X) 0 = A * U at e
  rw [tensor_zero, Matrix.mul_one] at e
  unfold U at e
  rw [mul_submatrix_one] at e
  exact congrArg (fun P : Matrix D (Fin 0 → Unit) ℂ => P i default) e.symm

theorem reflects_of_product (n : Compatible N)
    (cj : ∀ X, N (conjInput X) = (M X).map star)
    (iv : ∀ X, N (invInput X) = (M X)⁻¹) : Reflects N M := by
  intro X Y
  change N ((conjInput X).prod ((invInput Y).prod (unitInput L Y.D))) = _
  rw [compatible_product n, compatible_product n, cj, iv, compatible_unit n]
  rfl

end CircleLimits
#print axioms CircleLimits.reverseInput
#print axioms CircleLimits.Reflects
#print axioms CircleLimits.conjInput
#print axioms CircleLimits.invInput
#print axioms CircleLimits.unitInput
#print axioms CircleLimits.compatible_unit
#print axioms CircleLimits.reflects_of_product
