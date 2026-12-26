import TwinGap
import ReadInverse
import PureEnergy

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L]

def dualVal (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) : ℝ :=
  (star (star x) ⬝ᵥ readOp k (twin W) *ᵥ star x).re

theorem dual_eval (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) :
    dualVal k W x = inverseForm ((readOp k (twin W))⁻¹) (star x) := by
  let A : Sq W.D := readOp k (twin W)
  have a : A.PosDef := read_pos k (twin W)
  change (star (star x) ⬝ᵥ A *ᵥ star x).re = inverseForm (A⁻¹) (star x)
  rw [inverseForm, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp a.isUnit)]

theorem dual_pair {D : Type} [Fintype D] (x y : D → ℂ) :
    (star y ⬝ᵥ star x).re = (y ⬝ᵥ x).re := by
  rw [star_dotProduct y (star x), Complex.star_def, Complex.conj_re, star_star, dotProduct_comm]

theorem dual_lower (k : PhaseLabel L) (W : Packet L) (x : W.D → ℂ) :
    dualVal k W x ≤ low k W x := by
  let A : Sq W.D := readOp k (twin W)
  have a : A.PosDef := read_pos k (twin W)
  obtain ⟨y, eq⟩ := inverse_tangent a.inv (star x)
  have e : (star y ⬝ᵥ A⁻¹ *ᵥ y).re = low k (twin W) y := read_value k (twin W) y
  rw [dual_pair, e] at eq
  exact ((dual_eval k W x).trans eq).trans_le
    (sub_le_iff_le_add.mpr (sub_nonneg.mp (gap_low k W x y)))

theorem dual_support (k : PhaseLabel L) (W : Packet L) (x y : W.D → ℂ) :
    2 * (y ⬝ᵥ x).re - low k (twin W) y ≤ dualVal k W x := by
  let A : Sq W.D := readOp k (twin W)
  have a : A.PosDef := read_pos k (twin W)
  have b := energy_tangent a.inv (star x) y
  have e : (star y ⬝ᵥ A⁻¹ *ᵥ y).re = low k (twin W) y := read_value k (twin W) y
  rw [dual_pair, e] at b
  exact b.trans_eq (dual_eval k W x).symm

theorem twin_matrix (k : PhaseLabel L) (W : Packet L)
    (h : ∀ x, low k W x = dualVal k W x) :
    readOp k (twin W) = ((readOp k W)⁻¹).map star := by
  let A : Sq W.D := readOp k (twin W)
  let B : Sq W.D := (readOp k W)⁻¹
  have a : A.PosDef := read_pos k (twin W)
  have b : B.PosDef := (read_pos k W).inv
  change A = (Bᴴ)ᵀ
  rw [b.1.eq]
  apply quad_unique a b.transpose
  intro y
  have r := ((read_value k W (star y)).trans (h (star y))).symm
  change (star (star (star y)) ⬝ᵥ A *ᵥ star (star y)).re =
    (star (star y) ⬝ᵥ B *ᵥ star y).re at r
  simp only [star_star] at r
  rw [r, mulVec_transpose, dotProduct_comm (star y), ← dotProduct_mulVec]

end CircleRead

#print axioms CircleRead.dualVal
#print axioms CircleRead.dual_eval
#print axioms CircleRead.dual_pair
#print axioms CircleRead.dual_lower
#print axioms CircleRead.dual_support
#print axioms CircleRead.twin_matrix
