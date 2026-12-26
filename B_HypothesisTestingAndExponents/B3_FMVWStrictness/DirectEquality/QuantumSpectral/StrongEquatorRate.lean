import QuantumSpectral.StrongEquator
import QuantumSpectral.StrongRate
import QuantumSpectral.ReadoutCoord
import QuantumSpectral.OrderNet

/-! The exact success probability and exponent against the full equator. -/
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

private theorem half_power (n : ℕ) : ((2 : ℝ)⁻¹)^n = Real.exp (-(n:ℝ)*Real.log 2) := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
    inv_pow]

theorem equator_grid_upper {F : Set (Space 2)} (hfam : StateFamily F)
    {n k : ℕ} {p : Fin k → Circle} {w : Fin k → ℝ} (hw : Prior w)
    (dom : MixedDom (phaseFamily ∘ p) (phaseState 0) n w)
    (hmem : ∀ i, equatorPoint (p i) ∈ F) (r : ℝ) :
    bestSuccess {phaseState 0} F n r ≤ Real.exp (-(n:ℝ)*(r - Real.log 2)) := by
  obtain ⟨f,hf,lo,hi⟩ := best_realized phase_center_family hfam n r
  have avg := (mixed_iff_trials (A := phaseFamily ∘ p) (fun i => phase_positive (p i))
    (phase_positive 0) hw.1).mp dom f hf.trial
  have point (z : Circle) (hz : equatorPoint z ∈ F) : f (phaseFamily z) ≤ Real.exp (-(n:ℝ)*(r - Real.log 2)) := by
    have b := hi _ hz
    have pos : (phaseFamily z).PosSemidef := phase_positive z
    rw [equatorPoint, hf.trial.scaling pos (by positivity), half_power] at b
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-(n:ℝ)*Real.log 2))
    rw [← Real.exp_add, show -(n:ℝ)*Real.log 2 + -n*(r - Real.log 2) = -n*r by ring]
    exact b
  refine (lo _ (mem_singleton _)).trans (avg.trans ?_)
  calc
    _ ≤ ∑ i, w i * Real.exp (-(n:ℝ)*(r - Real.log 2)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point (p i) (hmem i)) (hw.1 i)
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

theorem equator_test (n : ℕ) :
    ∃ f : Space 2 → ℝ, Readout 2 n f ∧ f (phaseState 0) = 1 ∧
      ∀ Y ∈ equator, f Y = Real.exp (-(n:ℝ)*Real.log 2) := by
  have diag : Readout 2 n (fun Z => (Z 0 0).re ^ n) := by
    simpa only [one_mul] using (readout_coord (0 : Fin 2)).pow n
  refine ⟨_,diag,by simp [phaseState,vecMulVec_apply],?_⟩
  rintro _ ⟨z,rfl⟩
  have d : (equatorPoint z 0 0).re = (2:ℝ)⁻¹ := by
    rw [equatorPoint, Matrix.smul_apply, Complex.smul_re, smul_eq_mul]
    simp [phaseFamily, phaseState, vecMulVec_apply]
  rw [d, half_power]

private theorem equator_lower (n : ℕ) (r : ℝ) :
    StrongFeasible {phaseState 0} equator n r (Real.exp (-(n:ℝ)*max 0 (r - Real.log 2))) := by
  obtain ⟨f,hf,one,b⟩ := equator_test n
  have hc : Real.exp (-(n:ℝ)*max 0 (r - Real.log 2)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simp) (le_max_left _ _))⟩
  refine ⟨_,hf.scale hc,?_,?_⟩
  · rintro _ rfl
    rw [one, mul_one]
  · intro Y hY
    rw [b Y hY, ← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (sub_le_iff_le_add.mp (le_max_right (0:ℝ) (r - Real.log 2))) (by simp))

theorem equator_best (n : ℕ) (r : ℝ) :
    bestSuccess {phaseState 0} equator n r = Real.exp (-(n:ℝ)*max 0 (r - Real.log 2)) := by
  refine le_antisymm ?_ ((equator_lower n r).le_best phase_center_family)
  rcases le_total (r - Real.log 2) 0 with h|h
  · rw [max_eq_left h, mul_zero, Real.exp_zero]
    exact (best_bounds phase_center_family equator_family n r).2
  · rw [max_eq_right h]
    obtain ⟨p,w,hw,dom⟩ := phase_blocks n
    exact equator_grid_upper equator_family hw (dom n le_rfl) (fun i => ⟨p i,rfl⟩) r

theorem equator_rate (r : ℝ) :
    strongRate {phaseState 0} equator r = max 0 (r - Real.log 2) := by
  apply tendsto_nhds_unique (rate_tendsto phase_center_family equator_family r)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [equator_best, Real.log_exp, neg_mul, neg_neg, mul_div_cancel_left₀ _ hx.ne']

end QuantumSpectral
