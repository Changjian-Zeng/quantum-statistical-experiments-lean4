import QuantumCommon.PulseReturnAnalytic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace QuantumCommon
open Filter Topology

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E] [ContinuousStar E]
    [ProperSpace E]

/-- A single sequence works for all real shifts. Continuity of the orbit
    homomorphism is unnecessary. -/
theorem pulse_compact (W : ℝ → E) (hw : ∀ s t, W (s+t) = W s * W t)
    (hu : ∀ s, star (W s) * W s = 1) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      ∀ s, Tendsto (fun n => W (T n+s)) atTop (𝓝 (W s)) := by
  have hmem (n : ℕ) : W n ∈ Metric.closedBall (0:E) (‖(1:E)‖+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have h := CStarRing.norm_star_mul_self (x := W n)
    rw [hu] at h
    nlinarith only [h,sq_nonneg (‖W n‖-1),norm_nonneg (W n)]
  obtain ⟨a,_,φ,hφ,hs⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := fun n => W n) hmem
  change Tendsto (fun n => W (φ n)) atTop (𝓝 a) at hs
  have ha : star a * a = 1 := by
    apply tendsto_nhds_unique (hs.star.mul hs)
    simp only [hu]
    exact tendsto_const_nhds
  let T := fun n => (φ (n+n) : ℝ) - φ n
  have hT : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    unfold T
    rw [le_sub_iff_add_le]
    exact_mod_cast hφ.add_le_nat n n
  have hd : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hlim : Tendsto (fun n => W (T n)) atTop (𝓝 1) := by
    rw [← ha]
    apply (hs.star.mul (hs.comp hd)).congr'
    refine Eventually.of_forall fun n => ?_
    change star (W (φ n)) * W (φ (n+n)) = W (T n)
    rw [show (φ (n+n) : ℝ) = φ n + T n by unfold T; ring,hw,← mul_assoc,hu,one_mul]
  refine ⟨T,hT,fun s => ?_⟩
  simpa only [hw,one_mul] using
    hlim.mul (tendsto_const_nhds (x := W s) (f := atTop))

end QuantumCommon
