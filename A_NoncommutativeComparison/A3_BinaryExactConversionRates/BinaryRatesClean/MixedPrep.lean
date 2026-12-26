import JointAux

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2500000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {A : Sq J}

def mixedPrep (D : Type) [Fintype D] [DecidableEq D] (ha : IsQuantumState A) :
    CPTPMap D (D × J) :=
  kraus_channel (fun k : J => winLift (1:Sq D) (fun j => CFC.sqrt A j k)) (by
    let R := CFC.sqrt A
    have rh : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
    have sq : Rᴴ * R = A := by rw [rh]; exact CFC.sqrt_mul_sqrt_self _ ha.1.nonneg
    have tot : ∑ k : J, jdGramSize (fun j => R j k) ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum,Complex.ofReal_one,← ha.2]
      conv_rhs => rw [← sq]
      simp only [← lift_mass_real,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
        Matrix.conjTranspose_apply,dotProduct,Pi.star_apply]
    change ∑ k : J, (winLift (1:Sq D) (fun j => R j k))ᴴ *
      winLift (1:Sq D) (fun j => R j k) = 1
    simp_rw [lift_mass D _ (lift_mass_real _)]
    rw [← Finset.sum_smul,tot,one_smul])

theorem mixed_apply (ha : IsQuantumState A) (T : Sq D) :
    (mixedPrep D ha).apply T = T ⊗ₖ A := by
  let R := CFC.sqrt A
  have rh : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have sq : R * Rᴴ = A := by rw [rh]; exact CFC.sqrt_mul_sqrt_self _ ha.1.nonneg
  rw [mixedPrep,kraus_channel_apply]
  conv_rhs => rw [← sq]
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  rw [Matrix.sum_apply,kronecker_apply, Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.mul_apply,winLift,Matrix.one_apply,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ),R]
  ring

theorem mixed_amp (I : Type) [Fintype I] [DecidableEq I]
    (ha : IsQuantumState A) (T : Sq (I × D)) :
    (amp I (mixedPrep D ha)).apply T =
      (T ⊗ₖ A).submatrix (Equiv.prodAssoc I D J).symm (Equiv.prodAssoc I D J).symm := by
  ext ⟨i,a,u⟩ ⟨j,b,v⟩ : 1
  rw [amp_apply,mixed_apply]
  rfl

end AnchorLift
#print axioms AnchorLift.mixedPrep
#print axioms AnchorLift.mixed_apply
#print axioms AnchorLift.mixed_amp
