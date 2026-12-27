import OrderReflect
import ArcMonotone
import WeightedRoot

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real
open JointGrid CongruentForms PeakForms SlopeForms CircleRead ArcOrder
open TargetForms ArcFamily
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 320000

variable {L : Type} [Fintype L] [DecidableEq L] {c : L → ℝ}

def elevated (b : L) (s : ArcFamily.Partition c) (X : Packet L) : ℝ :=
  traceValue (operator s) (∑ i, c i) (mirror b X)

theorem elevated_trace (b : L) (s : ArcFamily.Partition c) (X : Packet L) :
    elevated b s X =
      traceValue (TargetForms.overlap (readOp s.label) (partner s.label))
        ((∑ i, c i) / (2 * s.index.θ)) (mirror b X) :=
  operator_trace s _ _

theorem elevated_explicit (b : L) (s : ArcFamily.Partition c) (X : Packet L) :
    elevated b s X =
      traceValue (directPair (leftLabel s.label) (rightLabel s.label))
        ((∑ i, c i) / (2 * s.index.θ)) (mirror b X) := by
  rw [elevated_trace,direct_trace]

omit [Fintype L] in
theorem mirror_tensor (b : L) (X : Packet L) (n : ℕ) :
    mirror b (X.tensor n) = (mirror b X).tensor n := by
  have he (i : L) : (tensorPowerMat (X.val i) n)⁻¹ = tensorPowerMat (X.val i)⁻¹ n := by
    apply Matrix.inv_eq_right_inv
    rw [tensorPowerMat_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (X.hp i).isUnit),tensorPowerMat_one]
  unfold mirror packetOf Packet.tensor
  congr 1
  change mirrorAt b (fun i => tensorPowerMat (X.val i) n) =
    fun i => tensorPowerMat (mirrorAt b X.val i) n
  funext i
  by_cases hi : i = b
  · simp [hi,mirrorAt]
  simp only [mirrorAt,ite_eq_right hi,reflection,section_sqrt_tensor (X.hp b),
    he,tensorPowerMat_mul]

omit [Fintype L] in
theorem mirror_link (b : L) (X Y : Packet L) (R : Matrix X.D Y.D ℂ) (z : L → ℝ)
    (e : ∀ i, X.val i * R = exp (z i) • (R * Y.val i)) (i : L) :
    mirrorAt b X.val i * R = exp (mirrorLog b z i) • (R * mirrorAt b Y.val i) := by
  by_cases hi : i = b
  · simpa [mirrorAt,mirrorLog,hi] using e b
  have h := sqrt_weighted (X.hp b) (Y.hp b) (e b)
  have g := inv_weighted (X.hp i) (Y.hp i) (R := R) (z := -z i) (by rw [neg_neg,e])
  simp only [mirrorAt,mirrorLog,ite_eq_right hi,reflection]
  rw [Matrix.mul_assoc,h,Matrix.mul_smul,← Matrix.mul_assoc _ R (CFC.sqrt (Y.val b)),
    Matrix.mul_assoc _ _ R,g,Matrix.mul_smul,← Matrix.mul_assoc _ R (Y.val i)⁻¹,h]
  simp only [Matrix.smul_mul,smul_smul,← exp_add,Matrix.mul_assoc]
  rw [show z b / 2 + (-z i + z b / 2) = z b - z i by ring]

omit [DecidableEq L] in
theorem operator_link (s : ArcFamily.Partition c) (hd : 0 < ∑ i, c i) (X Y : Packet L)
    (R : Matrix X.D Y.D ℂ) (z : L → ℝ)
    (e : ∀ i, X.val i * R = exp (z i) • (R * Y.val i)) :
    operator s X * R = exp ((∑ i, z i * c i)/(∑ i, c i)) • (R * operator s Y) := by
  have h := pair_weighted s.label X Y R z e
  have p := compatible_read s.label
  have q := compatible_read (reflect s.label)
  refine mass_weighted (overlap_pos p q X) (overlap_pos p q Y) (exp_pos _) ?_ h
  change (∑ l, z l * pairMass (freq s.label) l) * (2 * s.index.θ)⁻¹ = _
  rw [Real.log_exp,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : pairMass (freq s.label) i = 2 * s.index.θ * degreePart c i := by
    rw [s.distribution]
    exact (s.index.law.2.2 (some i)).trans (mul_assoc _ _ _).symm
  rw [a,degreePart]
  field_simp [s.index.ht.ne',hd.ne']

theorem elevated_compress (b : L) (s : ArcFamily.Partition c)
    (hd : 0 < ∑ i, c i) (hb : c b = 1) (X : Packet L) (n : ℕ) :
    elevated b s (compress X n) = elevated b s X ^ n := by
  have u : elevated b s (X.tensor n) = elevated b s X ^ n := by
    rw [elevated,mirror_tensor,(trace_law hd (operator_compatible s)).tensor]
    rfl
  rw [← u,elevated,elevated,traceValue,traceValue]
  symm
  apply congrArg Complex.re
  obtain ⟨D, _, m, R, p, l, r, e⟩ := compress_frame X n
  refine matrix_trace p l r (fun j => ?_)
  have h := operator_link s hd (mirror b (X.tensor n)) (mirror b (compress X n)) (R j)
    (mirrorLog b (fun _ => log (m j)))
    (mirror_link b (X.tensor n) (compress X n) (R j) (fun _ => log (m j))
      (fun i => by rw [exp_log (p j), e, Complex.coe_smul]))
  exact mass_weighted ((operator_compatible s).pos (mirror b (X.tensor n)))
    ((operator_compatible s).pos (mirror b (compress X n))) (q := ∑ i, c i)
    (R := R j) (z := (∑ i, mirrorLog b (fun _ => log (m j)) i * c i)/(∑ i, c i))
    (p j) (by rw [div_mul_cancel₀ _ hd.ne',mirror_weight,← Finset.mul_sum,mirror_degree,hb,mul_one]) h

end OrderFamily
