import PinOrdLog

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {L : Type} [DecidableEq L] {w : L → ℝ} {i j : L}
theorem through_split (hi : w i < 0) (hj : w j < 0)
    (hne : i ≠ j) (t : ℝ) :
    Through w (Packet.one L)
      ((lineTest w (branch w i j t)).sum (lineTest w (branch w j i t))) := by
  have eq {s : ℝ} (hs : s < 0) : exp (-s * (log 2 / (-s)) / 2) ^ 2 = 2 := by
    rw [mul_div_cancel₀ _ (neg_pos.mpr hs).ne', sq, ← exp_add, add_halves,
      exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨halfFork Unit, ?_⟩
  intro k
  change Step (halfFork Unit) (1 : Sq Unit) (fromBlocks
    (exp (-w k * branch w i j t k / 2) • (1 : Sq Unit)) 0 0
    (exp (-w k * branch w j i t k / 2) • (1 : Sq Unit))) (w k)
  constructor
  · intro hs
    have ki : k ≠ i := fun a => (show w i ≠ 1 by linarith) (a ▸ hs)
    have kj : k ≠ j := fun a => (show w j ≠ 1 by linarith) (a ▸ hs)
    simp only [branch, ite_eq_right ki, ite_eq_right kj]
    change (halfFork Unit).apply (associated 1) ≤ associated (blk _ _)
    rw [hs,associated_one,halfFork,JointLift.fork_apply,
      associated_sum (Matrix.PosDef.one.smul (exp_pos _)) (Matrix.PosDef.one.smul (exp_pos _)),
      associated_line,exp_log (by norm_num : (0:ℝ)<1/2)]
    exact le_rfl
  intro hu
  by_cases ki : k = i
  · subst k
    simp only [branch, ite_eq_right hne]
    exact half_negative hi (exp_pos _) (exp_pos _) (Or.inl (eq hi).ge)
  by_cases kj : k = j
  · subst k
    simp only [branch, ite_eq_right ki]
    exact half_negative hj (exp_pos _) (exp_pos _) (Or.inr (eq hj).ge)
  simp only [branch, ite_eq_right ki, ite_eq_right kj]
  exact half_plain hu
variable [Fintype L] {f : Packet L → ℝ}
theorem split_value (r : ClosedReading w f) {i j : L}
    (hne : i ≠ j) (t : ℝ) :
    f (lineTest w (branch w i j t)) =
      exp (axis r (branch w i j 0) + t * coeff w f j) := by
  rw [axis_formula r, ← axis_expansion r, branch_decomp hne t, map_add, axis_single]

theorem split_unique (r : ClosedReading w f) {i j : L}
    (hi : w i < 0) (hj : w j < 0) (pi : 0 < coeff w f i) (pj : 0 < coeff w f j) :
    i = j := by
  by_contra hne
  have left := exp_vanish (axis r (branch w i j 0)) pj
  have right := exp_vanish (axis r (branch w j i 0)) pi
  have contra : 1 ≤ (0:ℝ) + 0 := by
    apply ge_of_tendsto (left.add right)
    apply Eventually.of_forall
    intro t
    have e := r.mono (through_split hi hj hne t)
    rw [r.one, r.add, split_value r hne, split_value r (Ne.symm hne)] at e
    exact e
  norm_num at contra

end PinOrd
#print axioms PinOrd.through_split
#print axioms PinOrd.split_value
#print axioms PinOrd.split_unique
