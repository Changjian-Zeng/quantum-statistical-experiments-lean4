import MeetSample

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G E : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def HasAnchor (Z : Fin 2 → Sq I) : Prop :=
  LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin

theorem anchor_eval (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) :
    u.form 0 (-1) = u.Hᴴ * Z 0 * u.H := by
  obtain ⟨U, fu, x, P, p⟩ := atAngle_spectrum (hz 0).1
  have a : atAnglePower (Z 0) (-2 * -1) = Z 0 := by
    rw [p.power (hz 0).1]
    simpa only [atAngleEval, show (-2 : ℝ) * -1 / 2 = 1 by norm_num, Real.rpow_one] using p.expand
  rw [u.form_restore hz, a]

theorem anchor_form (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) (_h : HasAnchor Z) :
    u.form 0 (-1) = u.Hᴴ * Z 0 * u.H := anchor_eval hz u

theorem anchor_restore (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) (h : HasAnchor Z) :
    u.H * u.form 0 (-1) * u.Hᴴ = Z 0 := by
  have hit : binFlagProj (Z 1) * Z 0 = Z 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (h (show Z 0 *ᵥ Pi.single i 1 ∈ LinearMap.range (Z 0).mulVecLin
      from ⟨Pi.single i 1, rfl⟩))
  have a := meet_columns u.common (binFlagProj_fix (Z 0)) hit
  have b : Z 0 * (u.H * u.Hᴴ) = Z 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, (hz 0).1.isHermitian.eq]
      using congrArg Matrix.conjTranspose a
  rw [anchor_form hz u h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc, b]

theorem anchor_kraus [Fintype E] (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {K : E → Matrix G I ℂ} (hk : ∑ e, (K e)ᴴ * K e = 1)
    (hb : ∀ i, ∑ e, K e * Z i * (K e)ᴴ = B i) (h : HasAnchor Z) :
    ∑ e, meetKraus u v K e * u.form 0 (-1) * (meetKraus u v K e)ᴴ = v.form 0 (-1) := by
  have eq : v.H * (∑ e, meetKraus u v K e * u.form 0 (-1) * (meetKraus u v K e)ᴴ) *
      v.Hᴴ = B 0 := by
    rw [Matrix.mul_sum, Matrix.sum_mul, ← hb 0, ← anchor_restore hz u h]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ v.Hᴴ, ← conjTranspose_mul,
      ← (meet_kraus u v hz hy hk hb).1 e, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [anchor_eval hy, ← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v.hi,
    Matrix.one_mul, Matrix.mul_assoc, v.hi, Matrix.mul_one]

end ArcOrder
#print axioms ArcOrder.HasAnchor
#print axioms ArcOrder.anchor_eval
#print axioms ArcOrder.anchor_form
#print axioms ArcOrder.anchor_restore
#print axioms ArcOrder.anchor_kraus
