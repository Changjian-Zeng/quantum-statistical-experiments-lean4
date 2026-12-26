import QuantumCommon.CornerFinal
import QuantumCommon.OrbitPhysicalClassical

/-! A reducing summand with orthogonal rows is classical. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder

variable {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}

theorem peak_flat [NeZero d] (hx : ∀ i, (X i).PosSemidef)
    (he : IsMinProjIn (rowComm X) E) (hz : X 0 * X 1 * E = 0) : E.rank ≤ 1 := by
  let Y := fun i => X i * E
  have hc (i) : E * X i = X i * E := he.1.1 i
  have he' : Eᴴ = E := he.1.2.1.eq
  have hh := he.1.2.2
  have hy (i) : (Y i).PosSemidef := by
    have h := (hx i).conjTranspose_mul_mul_same E
    rwa [he', hc, Matrix.mul_assoc, hh] at h
  have h0 : Y 0 * Y 1 = 0 := by
    unfold Y
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (X 0) E, hc, ← Matrix.mul_assoc,
      hz, Matrix.zero_mul]
  have h1 : Y 1 * Y 0 = 0 := by
    simpa only [conjTranspose_mul, (hy 0).isHermitian.eq, (hy 1).isHermitian.eq,
      conjTranspose_zero] using congrArg Matrix.conjTranspose h0
  have hr := rankExact_commuting_pair Y (fun i => (hy i).isHermitian) (h0.trans h1.symm)
  apply (block_rank_iff (NeZero.pos d) hy).mp hr
  refine ⟨⟨?_, he.1.2⟩, he.2.1, ?_⟩
  · intro i
    unfold Y
    rw [← Matrix.mul_assoc, hc]
  · intro F hf hn hef
    have hfe : F * E = F := by
      simpa only [conjTranspose_mul, he', hf.2.1.eq] using congrArg Matrix.conjTranspose hef
    refine he.2.2 F ⟨?_, hf.2⟩ hn hef
    intro i
    have hw : F * (X i * E) = X i * E * F := hf.1 i
    rwa [← hc i, ← Matrix.mul_assoc F E, hfe, hc i, Matrix.mul_assoc, hef] at hw

end QuantumCommon
