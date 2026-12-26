import MeetEndpoint
import ArcAnchorState

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I L : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem anchor_coiso (u : Charts Z) (p : HasAnchor Z) : u.J 0 * (u.J 0)ᴴ = 1 := by
  have h : binFlagProj (Z 1) * binFlagProj (Z 0) = binFlagProj (Z 0) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (p (arcOrbitProj_mem _ _))
  have a : binFlagProj (Z 0) * u.A 0 = u.A 0 := by
    rw [← u.range_eq, Matrix.mul_assoc, u.iso, Matrix.mul_one]
  have b : binFlagProj (Z 1) * u.A 0 = u.A 0 := by
    rw [← a, ← Matrix.mul_assoc, h]
  have e := meet_columns u.common a b
  rw [Charts.J, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc u.H, e, u.iso]

theorem anchor_unit (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) (p : HasAnchor Z) :
    (u.form 0 1)⁻¹ = u.form 0 (-1) := by
  obtain ⟨pos, eq⟩ := angle_power_one u hz 0
  have e : u.form 0 (-1) = (u.J 0)ᴴ * u.X 0 * u.J 0 := by
    rw [anchor_form hz u p, ← u.factor 0, conjTranspose_mul, Charts.X]
    simp only [Matrix.mul_assoc]
  have inv := Matrix.mul_nonsing_inv (u.X 0)
    ((Matrix.isUnit_iff_isUnit_det (u.X 0)).mp pos.isUnit)
  apply Matrix.inv_eq_left_inv
  rw [e, Charts.form, ← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (u.J 0) (u.J 0)ᴴ, anchor_coiso u p, Matrix.mul_one,
    Matrix.mul_assoc _ (u.X 0), inv, Matrix.mul_one, u.j_iso]

theorem anchor_sample (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) (p : HasAnchor Z)
    (a : L → Fin 2) (s : L → ℝ) (l : L) (e : a l = 0) (d : s l = 1) :
    (plusInput (sample u hz a s)).val l = u.Hᴴ * Z 0 * u.H := by
  exact (sample_plus u hz a s l).trans (by rw [e, d, anchor_unit hz u p, anchor_form hz u p])

omit [DecidableEq I] in
theorem anchor_swap (h : LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    HasAnchor (fun i => Z (Equiv.swap (0 : Fin 2) 1 i)) := by
  simpa only [HasAnchor, Equiv.swap_apply_left, Equiv.swap_apply_right] using h

omit [DecidableEq I] in
theorem anchor_equal (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin) :
    HasAnchor Z ∧ HasAnchor (fun i => Z (Equiv.swap (0 : Fin 2) 1 i)) :=
  ⟨h.le, anchor_swap h.ge⟩

end ArcOrder
#print axioms ArcOrder.anchor_coiso
#print axioms ArcOrder.anchor_unit
#print axioms ArcOrder.anchor_sample
#print axioms ArcOrder.anchor_swap
#print axioms ArcOrder.anchor_equal
