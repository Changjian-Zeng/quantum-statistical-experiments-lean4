import ArcDecay
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open Polynomial

theorem arc_window {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∃ (q : Polynomial ℂ) (b : ℝ), 0 < b ∧ q.eval 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ exp η ∧ (δ ≤ ‖z-1‖ → ‖q.eval z‖ ≤ exp (-b)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2+4/δ^2)
  let M := (k:ℝ)^2
  have hm : 0 < M := pow_pos (lt_trans (by positivity) hk) _
  let t := min (1/M^2) (η/M)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have tb : t * M^2 ≤ 1 := (le_div_iff₀ (by positivity : 0 < M^2)).mp (min_le_left _ _)
  have te : t * M ≤ η := (le_div_iff₀ hm).mp (min_le_right _ _)
  refine ⟨1 + C (t:ℂ) * arcSum k,t/2,half_pos ht,?_,fun z hz => ?_⟩
  · simp [arc_eval]
  simp only [eval_add,eval_one,eval_mul,eval_C]
  have b : ‖(arcSum k).eval z‖ ≤ M := arc_size k z hz
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    linarith [mul_le_mul_of_nonneg_left b ht.le,Real.add_one_le_exp η]
  · intro le
    exact arc_attenuate ht _ (arc_negative hd k hk hz le)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) ht.le).trans tb)

end NearForms
#print axioms NearForms.arc_window
