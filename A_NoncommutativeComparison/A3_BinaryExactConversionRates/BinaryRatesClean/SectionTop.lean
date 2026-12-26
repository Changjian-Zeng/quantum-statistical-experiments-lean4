import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert JointGrid CongruentForms PeakForms ExteriorPowers CircleLimits SingleSign
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {L : Type} {A B : ∀ W : Packet L, Sq W.D}

def coupled (A B : ∀ W : Packet L, Sq W.D) (W : Packet L) : Sq W.D :=
  CFC.sqrt (B W) * A W * CFC.sqrt (B W)

theorem coupled_pos {X : Packet L} (ha : (A X).PosDef) (hb : (B X).PosDef) :
    (coupled A B X).PosDef := by
  have r := (form_sqrt_pos hb).isUnit
  have p := ha.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt (B X))
  rw [form_root_self] at p
  exact p.posDef_iff_isUnit.mpr ((r.mul ha.isUnit).mul r)

theorem coupled_order (X : Packet L) [Nonempty X.D] (ha : (A X).PosDef) (hb : (B X).PosDef) :
    B X ≤ topValue (coupled A B) 1 X • (A X)⁻¹ := by
  let R := CFC.sqrt (B X)
  have r : R * R⁻¹ = 1 := form_root_mul_inv hb
  have l : R⁻¹ * R = 1 := mul_eq_one_comm.mp r
  have e : R * (coupled A B X)⁻¹ * R = (A X)⁻¹ := by
    change R * (R * A X * R)⁻¹ * R = _
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc R, r, Matrix.one_mul,
      Matrix.mul_assoc, l, Matrix.mul_one]
  have h := inverse_peak_order (M := coupled A B) X (coupled_pos ha hb)
  have s := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same R
  rw [show Rᴴ = R from form_root_self _, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, e, Matrix.mul_one,
    show R * R = B X from CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg] at s
  exact Matrix.le_iff.mpr s

theorem coupled_peak (X : Packet L) [Nonempty X.D] (ha : (A X).PosDef) (hb : (B X).PosDef)
    (u v : X.D → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ topValue (coupled A B) 1 X * (inverseForm (A X) u * inverseForm (B X) v) := by
  have p := Matrix.le_iff.mp (coupled_order X ha hb)
  have e := (Complex.nonneg_iff.mp (p.dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul,
    ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at e
  have nn : 0 ≤ inverseForm (B X) v :=
    (Complex.nonneg_iff.mp (hb.inv.posSemidef.dotProduct_mulVec_nonneg v)).1
  rw [← mul_assoc]
  exact (inverse_cauchy hb v u).trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp e) nn)

theorem coupled_trace (X : Packet L) [Nonempty X.D] (ha : (A X).PosDef) (hb : (B X).PosDef) :
    topValue (coupled A B) 1 X ≤ (A X * B X).trace.re := by
  have h := coupled_pos ha hb
  have eq : (coupled A B X).trace = (A X * B X).trace := by
    rw [coupled, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg]
  have t := trace_eigen_power h.1 1
  rw [pow_one, pow_one, trace_diagonal] at t
  rw [← eq, t, Complex.re_sum, top_eigen X h, Real.rpow_one]
  exact (peak_bounds h.eigenvalues_pos).1

end TargetForms
#print axioms TargetForms.coupled
#print axioms TargetForms.coupled_pos
#print axioms TargetForms.coupled_order
#print axioms TargetForms.coupled_peak
#print axioms TargetForms.coupled_trace
