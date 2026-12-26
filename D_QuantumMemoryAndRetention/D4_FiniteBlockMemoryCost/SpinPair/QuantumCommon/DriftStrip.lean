import QuantumCommon.DriftJoin

noncomputable section
namespace QuantumCommon
open Real

variable {p q c s V r R ε l u δ μ M N : ℝ} {G D : ℝ → ℝ → ℝ → ℝ}

theorem DriftModel.strip (h : DriftModel G D V r δ δ μ M N)
    (hG : driftExtension p q c s V r R G)
    (hs : driftSandwich G V r ε l u) (he : ε ≤ R) (hd : δ ≤ ε/2)
    (hl : 0 < l) (hu : 0 < u) (hδ : 0 < δ)
    (hμ : 0 < μ) (hM : 0 < M) (hN : 0 < N) :
    ∃ ρ L U C W : ℝ, 0 < ρ ∧ 0 < L ∧ 0 < U ∧ 0 < C ∧ 1 ≤ W ∧
    ∃ z : ℝ → ℝ → ℝ, driftLipschitz V ρ C z ∧ z V V = r ∧
      ∀ w : ℝ, W ≤ w → driftFixed p q c s V r δ L U w z := by
  let ρ := driftRadius δ δ μ M
  have hρ : 0 < ρ := drift_radius_pos hδ hδ hμ hM.le
  obtain ⟨z,hz₀,hz,hroot⟩ := h.toDriftEquation.solution hδ hδ hμ hM.le
  refine ⟨ρ,driftLower l μ,driftUpper u N,M/μ,max 1 (4/ρ),hρ,
    by unfold driftLower; positivity,by unfold driftUpper; positivity,by positivity,
    le_max_left _ _,z,hz,hz₀,?_⟩
  intro w hw
  obtain ⟨hw₀,hw₁⟩ := max_le_iff.mp hw
  have hw' := zero_lt_one.trans_le hw₀
  have hw₂ : 4*(1/w^2) ≤ ρ := by
    rw [← mul_div_assoc, mul_one,div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀' hρ).mp hw₁).trans (mul_le_mul_of_nonneg_left
      (show w ≤ w^2 by nlinarith only [hw₀]) hρ.le)
  have hw₃ : 4*(1/w^2) ≤ δ := hw₂.trans (min_le_left _ _)
  have hsmall : 1/w^2 + δ < ε := by linarith only [hd,hw₃,hδ]
  have hsol (t f) (ht : stripZone V w t) (hf : stripZone V w f) :=
    hroot t f ((drift_zone hw' ht).trans hw₂) ((drift_zone hw' hf).trans hw₂)
  apply drift_models_fixed h hw' hw₃ hl.le hu.le hμ.le hN.le hsol
  · intro t f ht hf
    exact h.height hs hw' hw₃ hsmall hμ.le hl.le ht hf
      (hsol t f ht hf).1 (hsol t f ht hf).2
  · intro t f ht hf v hv
    exact (hG (1/w^2) v t f (by positivity)
      (by linarith only [hsmall,he,hv]) ht.1 ht.2 hf.1 hf.2).2

end QuantumCommon
