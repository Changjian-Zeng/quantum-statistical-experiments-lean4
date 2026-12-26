import ArcDistance
import StepApprox
import ArcCorrect

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

theorem step_sequence (i : PhaseLabel L) :
    ∃ k : ℕ → PhaseLabel L, (∀ n, Steps (k n)) ∧ (∀ n, freq (k n) = freq i) ∧
      Tendsto (fun n => gapMass (k n) i) atTop (𝓝 0) := by
  have : Nonempty L := ⟨i.pick 0⟩
  obtain ⟨u,_,p,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose j s e using fun n => step_approx i (u n) (p n)
  choose k a b c using fun n => arc_correct (j n) (s n) (freq i) (freq_nn i) (freq_total i)
  refine ⟨k,a,b,?_⟩
  have h : Tendsto (fun n => (Fintype.card L : ℝ) * u n + u n) atTop (𝓝 0) := by
    simpa using (t.const_mul (Fintype.card L : ℝ)).add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => gap_nn _ _) ?_
  intro n
  refine (gap_triangle _ (j n) _).trans (add_le_add ?_ (e n).le)
  rw [gap_comm]
  exact (c n).trans (mul_le_mul_of_nonneg_left ((freq_dist _ _).trans (e n).le) (by positivity))

end CircleRead
#print axioms CircleRead.step_sequence
