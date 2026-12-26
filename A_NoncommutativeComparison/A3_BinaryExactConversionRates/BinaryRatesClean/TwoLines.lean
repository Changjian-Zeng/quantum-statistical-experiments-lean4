import ScalarFamily
import HalfChannel

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {L : Type} [DecidableEq L] {w : L → ℝ} {i j : L}

def branch (w : L → ℝ) (i j : L) (t : ℝ) (k : L) : ℝ :=
  if k = i then log 2 / (-w i) else if k = j then t else log (1/2)

theorem branch_across (hw : OpenPowers w) (hi : w i < 0) (hj : w j < 0)
    (hne : i ≠ j) (t : ℝ) :
    Across w (Packet.one L).val
      (((lineTest w (branch w i j t)).sum (lineTest w (branch w j i t))).val) := by
  have eq {s : ℝ} (hs : s < 0) : exp (-s * (log 2 / (-s)) / 2) ^ 2 = 2 := by
    rw [mul_div_cancel₀ _ (neg_pos.mpr hs).ne', sq, ← exp_add, add_halves,
      exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨halfFork Unit, ?_⟩
  intro k
  change Full (halfFork Unit) (1 : Sq Unit) (fromBlocks
    (exp (-w k * branch w i j t k / 2) • (1 : Sq Unit)) 0 0
    (exp (-w k * branch w j i t k / 2) • (1 : Sq Unit))) (w k) 0
  by_cases ki : k = i
  · subst k
    simp only [branch, ite_eq_right hne]
    exact half_negative hi (exp_pos _) (exp_pos _) (Or.inl (eq hi).ge)
  by_cases kj : k = j
  · subst k
    simp only [branch, ite_eq_right ki]
    exact half_negative hj (exp_pos _) (exp_pos _) (Or.inr (eq hj).ge)
  simp only [branch, ite_eq_right ki, ite_eq_right kj]
  exact half_plain (hw k).2.1

theorem branch_decomp (hne : i ≠ j) (t : ℝ) :
    branch w i j t = branch w i j 0 + Pi.single j t := by
  funext k
  by_cases e : k = j
  · subst k
    simp [branch, hne.symm]
  simp [branch, e, Pi.single_eq_of_ne]

end SingleSign
#print axioms SingleSign.branch
#print axioms SingleSign.branch_across
#print axioms SingleSign.branch_decomp
