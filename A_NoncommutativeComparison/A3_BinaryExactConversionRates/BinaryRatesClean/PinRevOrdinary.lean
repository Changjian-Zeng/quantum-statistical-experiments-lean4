import PinRevScalar

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open ArcOrder (anchorWeight)

theorem sum_of_log [Fintype L] (F : (L → ℝ) →+ ℝ) (mono : Monotone F) :
    ∃ c : L → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ x : L → ℝ, F x = ∑ i, x i * c i := by
  classical
  have pn (i : L) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F (Pi.single i t) := by
    rw [← map_zero F]
    apply mono
    intro j
    simp only [Pi.single_apply,Pi.zero_apply]
    split <;> simp [ht]
  refine ⟨fun i => F (Pi.single i 1),fun i => pn i 1 zero_le_one,?_⟩
  intro x
  have e : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  apply AnchorRates.positive_additive (fun t => F (Pi.single i t)) _ (pn i)
  intro a b
  rw [← map_add]
  congr 1
  funext j
  simp only [Pi.single_apply,Pi.add_apply]
  split <;> simp

variable {f : Packet (Option L) → ℝ}
theorem ordinary [Finite L] [Fintype (Active w)] (hw : OpenPowers w) (r : Reverse w f) :
    ∃ c, Ordinary c (evaluate w f) ∧
      ∑ i, anchorWeight (fun j : Active w => w j.val) i * c i = 1 := by
  have m : Monotone (scalarLog hw r) :=
    fun x y h => log_le_log (scalar_pos hw r x) (scalar_mono hw r h)
  obtain ⟨c,hc,e⟩ := sum_of_log (scalarLog hw r) m
  have h : ∑ i, anchorWeight (fun j : Active w => w j.val) i * c i = 1 := by
    rw [← e]
    change log (evaluate w f (scalarInput _)) = 1
    rw [scalar_weight hw r,log_exp]
  refine ⟨c,⟨hc,?_,?_,?_,?_,?_,evaluate_unitary hw r,?_⟩,h⟩
  · obtain ⟨i,hi,g⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, anchorWeight (fun j : Active w => w j.val) i * c i ≠ 0 by rw [h]; exact one_ne_zero)
    exact Finset.sum_pos' (fun i _ => hc i) ⟨i,hi,(hc i).lt_of_ne
      (fun q => g (by rw [← q,mul_zero]))⟩
  · intro X hX
    let _ : Nonempty (restore w X).D := hX
    exact eval_pos hw r _
  · intro X Y
    rw [evaluate,restore_sum,r.sum]
    rfl
  · intro X Y
    rw [evaluate,restore_prod,r.prod]
    rfl
  · intro x
    rw [← e]
    exact (exp_log (scalar_pos hw r x)).symm
  · intro E fe de X Y hx hy g
    exact restore_order hw r hx hy g

end PinRev
#print axioms PinRev.sum_of_log
#print axioms PinRev.ordinary