import PeakConclusion
import TraceConclusion

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms QCert Matrix

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem compatible_parts (m : Compatible M) {X Y Z : Packet L} (p : Parts X Y Z) :
    p.u * M Y = M X * p.u := by
  have reverse : p.wᴴ * p.u = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose p.orthogonal
  have iso : (fromCols p.u p.w)ᴴ * fromCols p.u p.w = 1 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
      p.iso, p.iso', p.orthogonal, reverse, fromBlocks_one]
  have coiso : fromCols p.u p.w * (fromCols p.u p.w)ᴴ = 1 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, p.total]
  have link : Links X (Y.sum Z) (fromCols p.u p.w) := by
    intro j
    change fromCols p.u p.w * fromBlocks (Y.val j) 0 0 (Z.val j) = X.val j * fromCols p.u p.w
    rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
      p.first j, p.second j, Matrix.mul_fromCols]
  have e := m.unitary (Y.sum Z) X (fromCols p.u p.w) iso coiso link
  rw [m.add] at e
  change fromCols p.u p.w * fromBlocks (M Y) 0 0 (M Z) = M X * fromCols p.u p.w at e
  rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_fromCols] at e
  ext a b : 1
  exact congrArg (fun A : Matrix X.D (Y.D ⊕ Z.D) ℂ => A a (Sum.inl b)) e

theorem compatible_frame (m : Compatible M) {X Y : Packet L} {U : Matrix X.D Y.D ℂ}
    (t : Links X Y U) (i : Uᴴ * U = 1) : U * M Y = M X * U := by
  let P := U * Uᴴ
  have hp : P.IsHermitian := by
    unfold P
    exact isHermitian_mul_conjTranspose_self U
  have ip : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U Uᴴ, i, Matrix.mul_one]
  have cp : Links X X P := t.comp t.star
  have hq : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hp
  have iq : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ip, sub_self, sub_zero]
  have cq : Links X X (1 - P) := by
    intro j
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, cp j]
  obtain ⟨Z, V, vi, vr, vl⟩ := projection_frame hq iq cq
  have total : U * Uᴴ + V * Vᴴ = 1 := by
    change P + V * Vᴴ = 1
    rw [vr, add_sub_cancel]
  exact compatible_parts m (show Parts X Y Z from ⟨U, V, i, vi, total, t, vl⟩)

end ExteriorPowers

#print axioms ExteriorPowers.compatible_parts
#print axioms ExteriorPowers.compatible_frame
