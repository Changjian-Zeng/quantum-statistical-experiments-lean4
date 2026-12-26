import QuantumSpectral.MeetShortExample

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


theorem short_carried_iff {B X : Space d} (pb : B.PosSemidef) :
    carried B X ↔ supportProj B * X=X := by
  constructor
  · intro h
    have z := h (1-supportProj B) (by
      rw [Matrix.sub_mul,Matrix.one_mul,supportProj_mul_self_psd (moment_isPSD pb),sub_self])
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z
    exact z.symm
  · intro h Z hz
    have k := congrArg conjTranspose hz
    rw [conjTranspose_mul,pb.isHermitian.eq,conjTranspose_zero] at k
    have v := congrArg conjTranspose ((support_kills_iff pb _).mpr k)
    rw [conjTranspose_mul,(supportProj_isHermitian pb.isHermitian).eq,
      conjTranspose_conjTranspose,conjTranspose_zero] at v
    rw [← h,← Matrix.mul_assoc,v,Matrix.zero_mul]

theorem short_meet (X : Space 4) :
    shortJ*X=X ↔ supportProj shortP*X=X ∧ supportProj shortQ*X=X := by
  constructor
  · intro h
    rw [← h,← Matrix.mul_assoc,short_support_P,← Matrix.mul_assoc,short_support_Q]
    exact ⟨rfl,rfl⟩
  · rintro ⟨p,q⟩
    exact shortJ_fix ((short_carried_iff shortP_flat.1).mpr p)
      ((short_carried_iff shortQ_flat.1).mpr q)

theorem short_intersection :
    LinearMap.range shortJ.mulVecLin =
      LinearMap.range shortP.mulVecLin ⊓ LinearMap.range shortQ.mulVecLin :=
  meet_range shortP_flat.1 shortQ_flat.1 short_meet shortJ_idem

theorem short_dimension :
    Module.finrank ℂ (LinearMap.range shortP.mulVecLin ⊓ LinearMap.range shortQ.mulVecLin :
      Submodule ℂ (Fin 4 → ℂ)) = 2 :=
  (meet_rank shortP_flat.1 shortQ_flat.1 short_meet shortJ_idem).symm.trans shortJ_rank

end QuantumSpectral

#print axioms QuantumSpectral.short_carried_iff
#print axioms QuantumSpectral.short_meet
#print axioms QuantumSpectral.short_intersection
#print axioms QuantumSpectral.short_dimension
