import SimplePacket

noncomputable section
namespace TraceStates
open JointGrid QCert Matrix
open scoped ComplexOrder MatrixOrder

theorem projection_frame {L : Type} {X : Packet L} {P : Sq X.D}
    (hh : P.IsHermitian) (hi : P * P = P) (hc : Links X X P) :
    ∃ Y : Packet L, ∃ U : Matrix X.D Y.D ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = P ∧ Links X Y U := by
  obtain ⟨D,fd,dd,U,iso,range_eq⟩ := WordFixed.projection_iso hh hi
  have inj : Function.Injective U.mulVec := by
    intro x y e
    simpa only [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec] using
      congrArg Uᴴ.mulVec e
  let Y : Packet L := ⟨D, fun i => Uᴴ * X.val i * U,
    fun i => (X.hp i).conjTranspose_mul_mul_same inj⟩
  have fix : P * U = U := by
    rw [← range_eq, Matrix.mul_assoc, iso, Matrix.mul_one]
  refine ⟨Y, U, iso, range_eq, ?_⟩
  intro i
  change U * (Uᴴ * X.val i * U) = X.val i * U
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, range_eq, hc i, Matrix.mul_assoc, fix]

end TraceStates
#print axioms TraceStates.projection_frame
