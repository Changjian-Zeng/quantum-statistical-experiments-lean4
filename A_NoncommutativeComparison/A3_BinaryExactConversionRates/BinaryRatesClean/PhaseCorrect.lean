import PhaseGap
import PhaseKeep
import PhaseDivide
import PhaseRatio

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

theorem label_correct (p : L → ℝ) (n : ∀ i, 0 ≤ p i) (t : ∑ i, p i = 1) :
    ∃ j, freq j = p ∧ gapMass k j ≤ Fintype.card L * dist (freq k) p := by
  let _ := directions_prob Unit
  have : Nonempty L := ⟨k.pick 0⟩
  obtain ⟨s,m,r,z⟩ := phase_keep k p n
  have c : (directions Unit).real sᶜ = ∑ i, (p i - min (freq k i) (p i)) := by
    rw [measureReal_compl m,probReal_univ,z,Finset.sum_sub_distrib,t]
  obtain ⟨j,h⟩ := phase_divide m.compl _ (fun i => sub_nonneg.mpr (min_le_right _ _)) c.symm
  obtain ⟨g,a,b⟩ := phase_patch k j m
  refine ⟨g,funext fun i => ?_,a.trans ?_⟩
  · rw [b,r,h]
    ring
  rw [c]
  calc
    _ ≤ ∑ _i : L, dist (freq k) p := by
      apply Finset.sum_le_sum
      intro i _
      have v := dist_le_pi_dist (freq k) p i
      rw [Real.dist_eq] at v
      rcases min_choice (freq k i) (p i) with h|h <;> rw [h]
      · linarith [(abs_le.mp v).1]
      · simp
    _ = _ := by simp

theorem read_adjust (p : L → ℝ) (n : ∀ i, 0 ≤ p i) (t : ∑ i, p i = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : PhaseLabel L, ∃ j, freq j = p ∧
      readOp i W ≤ Real.exp (C * dist (freq i) p) • readOp j W := by
  obtain ⟨C,a,b⟩ := read_ratio W
  refine ⟨C*Fintype.card L,by positivity,fun i => ?_⟩
  obtain ⟨j,h,u⟩ := label_correct i p n t
  refine ⟨j,h,(gap_le i W j C b).trans (ratio_exp (read_pos j W) ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left u a

end CircleRead
#print axioms CircleRead.label_correct
#print axioms CircleRead.read_adjust
