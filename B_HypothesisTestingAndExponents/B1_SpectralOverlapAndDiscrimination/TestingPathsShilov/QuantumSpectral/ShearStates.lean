import QuantumSpectral.FiniteInterior
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality

def shearState (z : Circle) : Space 2 := (1/3:ℝ) • shearFamily z
def white : Space 2 := (1/2:ℝ) • (1 : Space 2)

theorem shear_density (z : Circle) :
    (shearState z).PosDef ∧ (shearState z).trace = 1 := by
  refine ⟨(shear_positive z).smul (by norm_num : (0:ℝ) < 1/3),?_⟩
  have h11 : shearFamily z 1 1 = 2 := by
    rw [shearFamily,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [shear,RCLike.star_def,Complex.mul_conj']
  rw [shearState,trace_smul,Matrix.trace,Fin.sum_univ_two,diag_apply,diag_apply,shear_zero,h11]
  norm_num [Complex.real_smul]

theorem white_density : white.PosDef ∧ white.trace = 1 := by
  refine ⟨PosDef.one.smul (by norm_num : (0:ℝ) < 1/2),?_⟩
  norm_num [white,trace_smul,Complex.real_smul]

theorem shear_state_continuous : Continuous shearState :=
  shear_continuous.const_smul (1/3:ℝ)

theorem shear_critical : (2/3:ℝ) • white = (1/3:ℝ) • (1 : Space 2) := by
  rw [white,smul_smul]
  norm_num

theorem shear_state_scale {k n : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ) :
    MixedDom (shearState ∘ p) ((2/3:ℝ) • white) n w ↔ MixedDom (shearFamily ∘ p) 1 n w := by
  rw [shear_critical]
  exact mixed_scale (shearFamily ∘ p) 1 (show (0:ℝ) < 1/3 by norm_num) n w

theorem state_minimum (n : ℕ) :
    IsLeast {k | MinimalSize shearState ((2/3:ℝ) • white) n k} (n+1) := by
  simp only [MinimalSize,shear_state_scale]
  exact shear_minimum n

theorem state_max : TrialMax shearState ((2/3:ℝ) • white) := by
  intro n f hf
  obtain ⟨z,hz⟩ := shear_max n f hf
  refine ⟨z,?_⟩
  rw [shear_critical,shearState,hf.scaling PosSemidef.one (by norm_num : (0:ℝ) ≤ 1/3),
    hf.scaling (shear_positive z).posSemidef (by norm_num : (0:ℝ) ≤ 1/3)]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

private theorem zero_test : Trial 2 1 (fun Z => (Z 0 0).re) := by
  let v : Fin 2 → ℂ := ![1,0]
  let T := vecMulVec v (star v)
  have hp : T.PosSemidef := posSemidef_vecMulVec_self_star v
  refine ⟨_,tensor_positive hp 1,fun Z _ => ?_⟩
  rw [expectation, ← word_mul, matTensorPow_trace, pow_one]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two,T,vecMulVec_apply,Pi.star_apply]
  simp [v]

theorem state_ceiling {c : ℝ} (h : TrialMax shearState (c • white)) :
    c ≤ 2/3 := by
  obtain ⟨z,b⟩ := h 1 _ zero_test
  simp only [white,shearState,Matrix.smul_apply,shear_zero,Matrix.one_apply_eq,
    Complex.smul_re,Complex.one_re,smul_eq_mul] at b
  linarith

theorem state_best :
    IsGreatest {c : ℝ | 0 ≤ c ∧ TrialMax shearState (c • white)} (2/3) :=
  ⟨⟨by norm_num,state_max⟩, fun _ h => state_ceiling h.2⟩

theorem state_endpoint :
    Measured shearState ((2/3:ℝ) • white) ∧ ¬ AtomicDom shearState ((2/3:ℝ) • white) := by
  refine ⟨trial_measure shear_state_continuous (fun z => (shear_density z).1.posSemidef)
    (white_density.1.posSemidef.smul (by norm_num : (0:ℝ) ≤ 2/3)) state_max,?_⟩
  rintro ⟨k,p,w,hw,h⟩
  exact shear_failure p w hw ((shear_state_scale p w).mp (h k))

theorem state_atomic_iff {c : ℝ} (hc : 0 < c) :
    AtomicDom shearState (c • white) ↔ c < 2/3 := by
  constructor
  · intro h
    refine lt_of_le_of_ne ?_ (fun e => state_endpoint.2 (e ▸ h))
    obtain ⟨k,p,w,hw,all⟩ := h
    have : Nonempty (Fin k) := by
      cases k with
      | zero => simp [Prior] at hw
      | succ k => exact ⟨0⟩
    have max := (tensor_dominance (A := shearState ∘ p)
      (fun i => (shear_density (p i)).1.posSemidef) (white_density.1.posSemidef.smul hc.le)).1.mpr
        ⟨w,hw,all⟩
    apply state_ceiling
    intro n f hf
    obtain ⟨i,hi⟩ := max n f hf
    exact ⟨p i,hi⟩
  · intro h
    have t := finite_interior shear_state_continuous (fun z => (shear_density z).1)
      (white_density.1.posSemidef.smul (by norm_num : (0:ℝ) ≤ 2/3)) state_max
      (show 0 < c/(2/3) by positivity) ((div_lt_one (by norm_num : (0:ℝ)<2/3)).mpr h)
    rwa [smul_smul,div_mul_cancel₀ _ (by norm_num : (2/3:ℝ) ≠ 0)] at t

end QuantumSpectral