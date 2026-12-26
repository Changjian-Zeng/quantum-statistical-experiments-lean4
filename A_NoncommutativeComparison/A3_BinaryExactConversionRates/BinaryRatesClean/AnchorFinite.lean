import SquarePositive
import AnchorTensor

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms
open scoped MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

theorem anchor_overlap (hz : ∀ i, IsQuantumState (Z i)) (h : HasAnchor Z) :
    Z 0 * Z 1 ≠ 0 := by
  intro e
  have a : Z 0 * Z 0 = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨y, hy⟩ := h (show Z 0 *ᵥ Pi.single i 1 ∈ LinearMap.range (Z 0).mulVecLin
      from ⟨Pi.single i 1, rfl⟩)
    change Z 1 *ᵥ y = Z 0 *ᵥ Pi.single i 1 at hy
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, e, zero_mulVec, zero_mulVec]
  have z : Z 0 = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [(hz 0).1.isHermitian.eq, a, Matrix.trace_zero])
  have t := (hz 0).2
  rw [z, Matrix.trace_zero] at t
  exact zero_ne_one t

omit [DecidableEq I] in
theorem anchor_distinct (_hz : ∀ i, IsQuantumState (Z i))
    (p : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin) :
    Z 0 ≠ Z 1 := by
  intro e
  exact p.ne (by rw [e])

theorem square_cap (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) (ne : B 0 ≠ B 1) :
    ∃ r, r ∈ upperBounds (blockSlopes (plainBlocks Z B)) := by
  obtain ⟨r, hr⟩ := square_nonempty Z hy hny ne
  exact ⟨r, fun _ g => square_lower (square_necessary hz hy hnz hny g) hr⟩

end ArcOrder
#print axioms ArcOrder.anchor_overlap
#print axioms ArcOrder.anchor_distinct
#print axioms ArcOrder.square_cap
