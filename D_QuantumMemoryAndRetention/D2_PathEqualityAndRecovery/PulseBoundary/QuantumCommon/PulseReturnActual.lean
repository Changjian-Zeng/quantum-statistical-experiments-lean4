import QuantumCommon.PulseReturnOuter

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Set ℂ} {A : ℂ → PulseSpace ι κ} {H L : PulseSpace ι κ}

theorem pulse_outer_strip (hh : star H = H) (ho : IsPreconnected Ω)
    (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ha : AnalyticOnNhd ℂ A Ω) (h₀ : A 0 = 1)
    (hA : HasDerivAt A ((2:ℂ)⁻¹ • L) 0)
    (hu : ∀ t : ℝ, star (A (t*Complex.I)) * A (t*Complex.I) = 1)
    (htip : ∃ P : ℝ → PulseSpace ι κ, AnalyticAt ℝ P 0 ∧ ∀ᶠ t : ℝ in atTop,
      pulseBaseline H A (t*Complex.I) = P (Real.exp (-Real.pi*t/2))) :
    PulseStrip H L Ω (pulseBaseline H A)
      (fun t : ℝ => pulseNormalize L.1 (A (t*Complex.I)).1 (t*Complex.I))
      (fun t : ℝ => pulseNormalize L.2 (A (t*Complex.I)).2 (t*Complex.I)) := by
  refine ⟨hh,pulse_outer_self h₀ hA hu,ho,haxis,?_,?_,htip,?_⟩
  · intro z hz
    have hc : AnalyticAt ℂ (fun w : ℂ => -(w/2) • H) z := by
      have hs : AnalyticAt ℂ (fun w : ℂ => w * (2:ℂ)⁻¹) z :=
        analyticAt_id.mul analyticAt_const
      simp_rw [div_eq_mul_inv]
      exact hs.neg.smul analyticAt_const
    exact ((exp_analytic (𝕂:=ℂ) _).comp hc).mul (ha z hz)
  · simp [pulseBaseline,h₀,exp_zero]
  · intro t
    have hd : exp (-((t:ℂ)*Complex.I/2) • H) = star (pulseRotation H t) := by
      rw [pulse_rotation_adjoint hh,pulseRotation,neg_smul,smul_neg]
    rw [pulseBaseline,hd,← mul_assoc,mul_eq_one_comm.mp (pulse_rotation_star hh t),
      one_mul,pulseRotation,smul_neg,← neg_smul,pulse_exp_pair]
    rfl

theorem pulse_outer_generator (haxis : ∀ t : ℝ, t*Complex.I ∈ Ω)
    (ha : AnalyticOnNhd ℂ A Ω) :
    HasDerivAt A ((2:ℂ)⁻¹ • ((2:ℂ) • deriv A 0)) 0 := by
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  exact (ha 0 (by simpa using haxis 0)).differentiableAt.hasDerivAt

end QuantumCommon
