import WeightedFork
import SlopeSum

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {L : Type} [DecidableEq L] {w : L → ℝ} {j : L}

theorem slope_across (hw : OpenPowers w) (hj : w j < 0) (n : ℝ) (hn : 0 ≤ n) (t : ℝ) :
    Across w (Packet.one L).val
      (((lineTest w (firstLine w n)).sum (lineTest w (lastLine w j t))).val) := by
  have ha := (exp_pos (-n)).le
  have hb : 0 ≤ 1 - exp (-n) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hn))
  have hab : exp (-n) + (1 - exp (-n)) = 1 := by ring
  refine ⟨forkChannel Unit ha hb hab, ?_⟩
  intro i
  change Full (forkChannel Unit ha hb hab) (1 : Sq Unit) (fromBlocks
    (exp (-w i * firstLine w n i / 2) • (1 : Sq Unit)) 0 0
    (exp (-w i * lastLine w j t i / 2) • (1 : Sq Unit))) (w i) 0
  have ne := (hw i).2.2
  have e : exp (-n) * exp (-w i * firstLine w n i / 2) ^ 2 =
      exp (-(if 0 < w i then log 2 else 0)) := by
    rw [sq, ← exp_add, add_halves, ← exp_add, firstLine, neg_mul, mul_sub,
      mul_div_cancel₀ _ ne, mul_div_cancel₀ _ ne]
    congr 1
    ring
  rcases lt_or_gt_of_ne ne with hi|hi
  · apply fork_negative ha hb hab hi (exp_pos _) (exp_pos _)
    rw [e, ite_eq_right hi.not_gt, neg_zero, exp_zero]
  · have ij : i ≠ j := by
      rintro rfl
      exact hi.not_ge hj.le
    have g : exp (-w i * lastLine w j t i / 2) ^ 2 = exp (-(log 2)) := by
      rw [sq, ← exp_add, add_halves, lastLine, ite_eq_right ij, neg_mul, mul_div_cancel₀ _ ne]
    apply fork_positive ha hb hab hi (hw i).2.1 (exp_pos _) (exp_pos _)
    rw [e, ite_eq_left hi, g, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith

theorem signed_slope [Fintype L] {f : Packet L → ℝ} (hw : OpenPowers w) (r : Reading w f)
    {j : L} (hj : w j < 0) (pj : 0 < coeff w f j) : (∑ i, coeff w f i / w i) ≤ 0 :=
  conditional_slope hw r pj (slope_across hw hj)

end SingleSign

#print axioms SingleSign.slope_across
#print axioms SingleSign.signed_slope
