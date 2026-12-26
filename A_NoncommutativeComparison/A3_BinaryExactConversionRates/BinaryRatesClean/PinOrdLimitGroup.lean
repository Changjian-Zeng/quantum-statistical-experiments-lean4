import Mathlib
import FrameHull
import PacketBase

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

abbrev Rot (D : Type) [Fintype D] [DecidableEq D] := ↥(unitary (Sq D))

variable {D : Type} [Fintype D] [DecidableEq D]

theorem rot_iso (U : Rot D) : U.valᴴ * U.val = 1 := U.property.1

theorem rot_coiso (U : Rot D) : U.val * U.valᴴ = 1 := U.property.2

theorem square_norm (A : Sq D) : ‖A‖ ^ 2 = ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt]
  · simp only [Real.rpow_ofNat]
  · positivity

theorem trace_norm (A : Sq D) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [square_norm,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
    conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm,← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem norm_rot (U : Rot D) : ‖U.val‖^2 = (Fintype.card D:ℝ) := by
  rw [trace_norm,rot_iso,Matrix.trace_one,Complex.natCast_re]

theorem norm_diff (U V : Rot D) : ‖(U⁻¹ * V).val - 1‖ = ‖V.val - U.val‖ := by
  have e : (U⁻¹ * V).val - 1 = U.valᴴ * (V.val - U.val) := by
    rw [Matrix.mul_sub,rot_iso]
    rfl
  rw [e]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [trace_norm,trace_norm,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc U.val U.valᴴ,rot_coiso,Matrix.one_mul]

theorem rot_compact (D : Type) [Fintype D] [DecidableEq D] : CompactSpace (Rot D) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0:Sq D) (Real.sqrt (Fintype.card D))).of_isClosed_subset
    isClosed_unitary ?_
  intro U h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (norm_rot (D:=D) ⟨U,h⟩).le

attribute [local instance] rot_compact

def whole (D : Type) [Fintype D] [DecidableEq D] :
    TopologicalSpace.PositiveCompacts (Rot D) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def ambient (D : Type) [Fintype D] [DecidableEq D] : Measure (Rot D) := Measure.haarMeasure (whole D)

theorem ambient_prob (D : Type) [Fintype D] [DecidableEq D] :
    IsProbabilityMeasure (ambient D) := by
  exact ⟨Measure.haarMeasure_self (K₀ := whole D)⟩

theorem ambient_inv (D : Type) [Fintype D] [DecidableEq D] :
    (ambient D).IsMulLeftInvariant := by
  unfold ambient
  infer_instance

def cosine (U : Rot D) := U.val.trace.re / (Fintype.card D : ℝ)

theorem cos_dist [Nonempty D] (U : Rot D) :
    ‖U.val - 1‖^2 = 2 * (Fintype.card D : ℝ) * (1 - cosine U) := by
  rw [trace_norm,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    rot_iso,Matrix.mul_one,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_sub,Matrix.trace_conjTranspose,Matrix.trace_one]
  simp only [Complex.sub_re,Complex.natCast_re,Complex.star_def,Complex.conj_re]
  unfold cosine
  have h : (0:ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  ring

theorem cos_range [Nonempty D] (U : Rot D) : -1 ≤ cosine U ∧ cosine U ≤ 1 := by
  have h : (0:ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have a := norm_rot U
  have b : ‖(1:Sq D)‖^2 = (Fintype.card D:ℝ) := norm_rot 1
  have t := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le U.val (1:Sq D)) 2
  have e : ‖U.val - 1‖^2 ≤ 4 * (Fintype.card D:ℝ) := by
    nlinarith [sq_nonneg (‖U.val‖ - ‖(1:Sq D)‖)]
  rw [cos_dist] at e
  constructor
  · nlinarith
  · have g := sq_nonneg ‖U.val - 1‖
    rw [cos_dist] at g
    nlinarith

end PinOrd
#print axioms PinOrd.Rot
#print axioms PinOrd.rot_iso
#print axioms PinOrd.rot_coiso
#print axioms PinOrd.square_norm
#print axioms PinOrd.trace_norm
#print axioms PinOrd.norm_rot
#print axioms PinOrd.norm_diff
#print axioms PinOrd.rot_compact
#print axioms PinOrd.ambient
#print axioms PinOrd.ambient_prob
#print axioms PinOrd.ambient_inv
#print axioms PinOrd.cosine
#print axioms PinOrd.cos_dist
#print axioms PinOrd.cos_range
