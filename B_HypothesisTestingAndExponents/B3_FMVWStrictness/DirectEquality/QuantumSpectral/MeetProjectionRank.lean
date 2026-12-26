import QuantumSpectral.MeetProjection

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {P Q R X : Space d}

variable {B C : Space d}

theorem range_projection_iff (ir : R*R=R) (v : Fin d → ℂ) :
    v ∈ LinearMap.range R.mulVecLin ↔ R *ᵥ v = v := by
  constructor
  · rintro ⟨x,rfl⟩
    change R *ᵥ (R *ᵥ x) = R *ᵥ x
    rw [mulVec_mulVec,ir]
  · exact fun e => ⟨v,e⟩

theorem range_support_iff (pb : B.PosSemidef) (v : Fin d → ℂ) :
    v ∈ LinearMap.range B.mulVecLin ↔ supportProj B *ᵥ v = v := by
  constructor
  · rintro ⟨x,rfl⟩
    change supportProj B *ᵥ (B *ᵥ x) = B *ᵥ x
    rw [mulVec_mulVec,supportProj_mul_self_psd (moment_isPSD pb)]
  · intro e
    have bs : B * matPosRpow B (-1) = supportProj B := by
      calc B * matPosRpow B (-1) = matPosRpow B 1 * matPosRpow B (-1) :=
            congrArg (· * matPosRpow B (-1)) (matPosRpow_one_eq_self (moment_isPSD pb)).symm
           _ = supportProj B := by
             rw [matPosRpow_mul_matPosRpow pb.isHermitian,add_neg_cancel]
             rfl
    refine ⟨matPosRpow B (-1) *ᵥ v,?_⟩
    change B *ᵥ (matPosRpow B (-1) *ᵥ v) = v
    rw [mulVec_mulVec,bs,e]

theorem replicate_columns (A : Space d) (v : Fin d → ℂ) :
    A * vecMulVec v (fun _ : Fin d => (1:ℂ)) = vecMulVec v (fun _ => (1:ℂ)) ↔
    A *ᵥ v = v := by
  rw [mul_vecMulVec]
  constructor
  · intro h
    funext i
    simpa only [vecMulVec_apply,mul_one] using congrArg (fun M : Space d => M i i) h
  · exact fun h => by rw [h]

theorem meet_range (pb : B.PosSemidef) (pc : C.PosSemidef)
    (eq : ∀ X, R*X=X ↔ supportProj B*X=X ∧ supportProj C*X=X) (ir : R*R=R) :
    LinearMap.range R.mulVecLin = LinearMap.range B.mulVecLin ⊓ LinearMap.range C.mulVecLin := by
  ext v
  rw [Submodule.mem_inf,range_projection_iff ir,range_support_iff pb,range_support_iff pc]
  simpa only [replicate_columns] using eq (vecMulVec v fun _ => (1:ℂ))

theorem meet_rank (pb : B.PosSemidef) (pc : C.PosSemidef)
    (eq : ∀ X, R*X=X ↔ supportProj B*X=X ∧ supportProj C*X=X) (ir : R*R=R) :
    R.rank = Module.finrank ℂ
      (LinearMap.range B.mulVecLin ⊓ LinearMap.range C.mulVecLin : Submodule ℂ (Fin d → ℂ)) := by
  rw [← meet_range pb pc eq ir]
  rfl

end QuantumSpectral

#print axioms QuantumSpectral.range_projection_iff
#print axioms QuantumSpectral.range_support_iff
#print axioms QuantumSpectral.replicate_columns
#print axioms QuantumSpectral.meet_range
#print axioms QuantumSpectral.meet_rank
