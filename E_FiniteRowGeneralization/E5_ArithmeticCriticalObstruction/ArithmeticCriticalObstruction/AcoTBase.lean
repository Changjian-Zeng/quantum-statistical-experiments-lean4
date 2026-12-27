import Mathlib

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def Omega : Set (ℝ × ℝ) :=
  {z | 2 < z.1 ∧ z.1 < 3 ∧ z.1 < z.2^3 ∧ z.2^3 < z.1^2}

def RatPoint (z : ℝ × ℝ) : Prop :=
  (∃ a : ℚ, (a:ℝ) = z.1) ∧ ∃ b : ℚ, (b:ℝ) = z.2

def Accept (z : ℝ × ℝ) : Prop :=
  ∃ t : ℚ, (t:ℝ) = Real.log z.2 / Real.log z.1

def RatRegion : Set (ℝ × ℝ) := {z | z ∈ Omega ∧ RatPoint z}

theorem omega_open : IsOpen Omega := by
  unfold Omega
  simp only [ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_fst (continuous_snd.pow 3)).inter
        (isOpen_lt (continuous_snd.pow 3) (continuous_fst.pow 2))))

theorem omega_exists : ((5/2,3/2) : ℝ × ℝ) ∈ Omega := by norm_num [Omega]

theorem region_exists : ((5/2,3/2) : ℝ × ℝ) ∈ RatRegion := by
  exact ⟨omega_exists,⟨5/2,by norm_num⟩,⟨3/2,by norm_num⟩⟩

theorem omega_bounds {u v : ℝ} (h : (u,v) ∈ Omega) :
    1 < u ∧ 1 < v ∧
      Real.log v / Real.log u ∈ Set.Ioo (1/3:ℝ) (2/3) := by
  obtain ⟨h₂,_,hu,hv⟩ := h
  change 2 < u at h₂
  change u < v^3 at hu
  change v^3 < u^2 at hv
  have ha : 1 < u := by linarith
  have hb : 1 < v := by
    by_contra! h'
    nlinarith [sq_nonneg v,mul_nonneg (show 0 ≤ 1-v by linarith) (sq_nonneg (v+1)),
      mul_nonneg (show 0 ≤ 1-v by linarith) (sq_nonneg v)]
  have hp : 0 < u := by linarith
  have hu' := Real.log_lt_log hp hu
  have hv' := Real.log_lt_log (hp.trans hu) hv
  rw [Real.log_pow] at hu'
  rw [Real.log_pow,Real.log_pow] at hv'
  push_cast at hu' hv'
  refine ⟨ha,hb,(lt_div_iff₀ (Real.log_pos ha)).mpr ?_,(div_lt_iff₀ (Real.log_pos ha)).mpr ?_⟩
  · linarith
  linarith

end ArithmeticCriticalObstruction

