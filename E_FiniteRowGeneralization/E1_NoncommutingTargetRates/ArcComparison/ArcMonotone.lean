import ArcSteps
import ArcCompression
import PacketCompare
import OrderColumnLift
import VanishLoss

/-! Polynomial dimensional losses vanish for every fixed pair of finite arc partitions. -/
noncomputable section
namespace ArcFamily
open CircleRead SlopeForms TargetForms ArcOrder WordFixed
open JointGrid CongruentForms PeakForms ExteriorPowers QCert RegularBridge Matrix
open QuantumCommon BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 2100000
variable {L : Type} [Fintype L] {c : L → ℝ}

theorem partition_mass (s : Partition c) (total : ∑ l, c l = 1) (l : L) :
    pairMass (freq s.label) l = 2 * s.index.θ * c l :=
  (marginal_sum s.label l).trans ((marginal_data s total).1 l)

def value (s : Partition c) : Packet L → ℝ := traceValue (operator s) 1

theorem overlap_value (s : Partition c) (X : Packet L) :
    value s X = traceValue (TargetForms.overlap (readOp s.label) (partner s.label))
      (1 / (2 * s.index.θ)) X := operator_trace s 1 X

theorem direct_value_eq (s : Partition c) (X : Packet L) :
    value s X = traceValue (directPair (leftLabel s.label) (rightLabel s.label))
      (1 / (2 * s.index.θ)) X := (overlap_value s X).trans (direct_trace _ _ _).symm

theorem read_weight (s : Partition c) (total : ∑ l, c l = 1) (X Y : Packet L)
    (R : Matrix X.D Y.D ℂ) (z : L → ℝ)
    (e : ∀ l, X.val l * R = Real.exp (z l) • (R * Y.val l)) :
    operator s X * R = Real.exp (∑ l, z l * c l) • (R * operator s Y) := by
  have h := pair_weighted s.label X Y R z e
  have p := compatible_read s.label
  have q := compatible_read (reflect s.label)
  refine mass_weighted (overlap_pos p q X) (overlap_pos p q Y) (exp_pos _) ?_ h
  change (∑ l, z l * pairMass (freq s.label) l) * (2 * s.index.θ)⁻¹ = _
  have pos := mul_pos _root_.two_pos s.index.ht
  rw [Real.log_exp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partition_mass s total, mul_comm (2 * s.index.θ), ← mul_assoc, mul_assoc (z l * c l),
    mul_inv_cancel₀ pos.ne', mul_one]

theorem value_trace (s : Partition c) (X : Packet L) :
    value s X = (operator s X).trace.re := by
  obtain ⟨P, x, p, hx, e⟩ := mass_spectrum ((operator_compatible s).pos X)
  change (massPower (operator s X) 1).trace.re = _
  rw [← e, mass_power p hx]
  simp only [Real.rpow_one]

theorem value_compress (s : Partition c) (total : ∑ l, c l = 1) (X : Packet L) (n : ℕ) :
    value s (compress X n) = value s X ^ n := by
  refine Eq.trans (b := value s (X.tensor n)) ?_
    ((trace_law one_pos (operator_compatible s)).tensor X n)
  rw [value_trace, value_trace]
  symm
  apply congrArg Complex.re
  obtain ⟨D, _, m, R, p, l, r, e⟩ := compress_frame X n
  refine matrix_trace p l r fun j => ?_
  have h := read_weight s total (X.tensor n) (compress X n) (R j) (fun _ => log (m j))
    (fun i => by rw [exp_log (p j), e, Complex.coe_smul])
  rwa [← Finset.mul_sum, total, mul_one, exp_log (p j)] at h

theorem value_dpi (s : Partition c) (total : ∑ l, c l = 1)
    {X Y : Packet L} [Nonempty X.D] [Nonempty Y.D] (h : Exact X.val Y.val) :
    value s X ≤ value s Y := by
  have pos : ∀ X : Packet L, Nonempty X.D → 0 < value s X :=
    (trace_law one_pos (operator_compatible s)).pos
  have q : 0 < 1 / (2 * s.index.θ) := one_div_pos.mpr (mul_pos _root_.two_pos s.index.ht)
  apply power_loss (pos X inferInstance) (pos Y inferInstance) q
    (Fintype.card X.D ^ 2) (Fintype.card X.D ^ 2 + Fintype.card Y.D ^ 2)
  intro n
  obtain ⟨E, _, K, card, norm, out⟩ := compress_map h n
  have push (l : L) (k : E) :
      K k * (compress X n).val l * (K k)ᴴ ≤ (compress Y n).val l := by
    rw [← out l]
    exact Finset.single_le_sum (f := fun j => K j * (compress X n).val l * (K j)ᴴ)
      (fun j _ => (((compress X n).hp l).posSemidef.mul_mul_conjTranspose_same _).nonneg)
      (Finset.mem_univ k)
  have t := packet_compare s.label (compress X n) (compress Y n) K norm push q
  have w := mul_le_mul_of_nonneg_right (loss_mono q (card_pairClass X.D n) card)
    (pow_nonneg (pos Y inferInstance).le n)
  rw [← value_compress s total X n, ← value_compress s total Y n, overlap_value, overlap_value]
  rw [← value_compress s total Y n, overlap_value] at w
  exact t.trans w

end ArcFamily
