import InverseOrder

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder

theorem order_component {D : Type} [Fintype D] [DecidableEq D] {A B : Sq D}
    (h : A.PosSemidef) (u : A ≤ B) (m : ℕ) (j : (Fin m → D) → ℂ) :
    component A m j ≤ component B m j := by
  have e := indexOrder_tensor_mono h (Matrix.le_iff.mp u) m
  have d := (Complex.nonneg_iff.mp (e.dotProduct_mulVec_nonneg j)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at d
  exact sub_nonneg.mp d

end CircleLimits

#print axioms CircleLimits.order_component
