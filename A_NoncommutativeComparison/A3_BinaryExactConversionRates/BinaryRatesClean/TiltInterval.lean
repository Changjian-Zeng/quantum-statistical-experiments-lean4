import EnvelopePositive
import ReverseLaw

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid Real
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L]

theorem slope_upper {v : L → ℝ} (nn : ∀ l, 0 ≤ v l) (tot : ∑ l, v l = 1)
    (y : L → ℝ) : slope v y ≤ ∑ l, |y l| := by
  have t := slope_lower nn tot (fun l => -y l)
  simpa only [slope, abs_neg, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using t

theorem tilt_interval {I : Type*} {p : I → L → ℝ} {N : I → ∀ W : Packet L, Sq W.D}
    (nn : ∀ i l, 0 ≤ p i l) (tot : ∀ i, ∑ l, p i l = 1)
    (ar : ∀ i (W : Packet L), (N i W)⁻¹ ≤ ∑ l, p i l • (W.val l)⁻¹)
    (W : Packet L) [Nonempty W.D] (y : L → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, exp (slope (p i) y) • (N i W)⁻¹ ≤ K • (1 : Sq W.D) := by
  obtain ⟨a, k, pa, pk, box⟩ := direction_interval
    (W := fun l => (W.val l)⁻¹) (fun l => (W.hp l).inv)
  have pos := mul_pos pk pa
  refine ⟨exp (∑ l, |y l|) * (k * a), mul_pos (exp_pos _) pos, ?_⟩
  intro i
  have bound : (N i W)⁻¹ ≤ (k * a) • (1 : Sq W.D) := by
    refine (ar i W).trans ?_
    calc
      _ ≤ ∑ l, p i l • ((k * a) • (1 : Sq W.D)) :=
        Finset.sum_le_sum fun l _ => smul_le_smul_of_nonneg_left (box l).2 (nn i l)
      _ = _ := by rw [← Finset.sum_smul, tot, one_smul]
  refine (smul_le_smul_of_nonneg_left bound (exp_pos (slope (p i) y)).le).trans ?_
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (slope_upper (nn i) (tot i) y)) pos.le)
    Matrix.PosSemidef.one.nonneg

end CircleLimits
#print axioms CircleLimits.slope_upper
#print axioms CircleLimits.tilt_interval
