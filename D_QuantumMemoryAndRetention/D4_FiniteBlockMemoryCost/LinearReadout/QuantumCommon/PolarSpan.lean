import QuantumCommon.PolarScalar
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace QuantumCommon
open Matrix Filter Topology ComplexConjugate

variable {d : ℕ}

/-- Membership in a fixed subspace propagates along an entire vector curve. -/
theorem polar_span (M : Submodule ℂ (Fin d → ℂ)) (f : ℂ → Fin d → ℂ)
    (hf : ∀ i, Differentiable ℂ (fun z => f z i))
    (h : ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ M) : f 1 ∈ M := by
  by_contra hn
  obtain ⟨φ, hφ, hm⟩ := Submodule.exists_le_ker_of_notMem hn
  have hd : Differentiable ℂ (fun z => φ (f z)) :=
    (LinearMap.toContinuousLinearMap φ).differentiable.comp (differentiable_pi.mpr hf)
  have he : (fun z => φ (f z)) =ᶠ[𝓝 (0:ℂ)] fun _ => (0:ℂ) := by
    filter_upwards [h] with z hz
    exact LinearMap.mem_ker.mp (hm hz)
  have hc : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  have ha := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
    (fun z _ => hc.analyticAt z) he
  exact hφ (congrFun ha 1)

theorem polar_span_mulVec (M : Submodule ℂ (Fin d → ℂ))
    (G : ℂ → Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ)
    (hg : ∀ i j, Differentiable ℂ (fun z => G z i j))
    (h : ∀ᶠ z in 𝓝 (0:ℂ), G z *ᵥ u ∈ M) : G 1 *ᵥ u ∈ M := by
  refine polar_span M (fun z => G z *ᵥ u) ?_ h
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Differentiable.fun_sum
  exact fun j _ => (hg i j).mul_const _

/-- The initial value can be any nonzero scalar multiple of the fixed matrix. -/
theorem polar_scaled {E : Matrix (Fin d) (Fin d) ℂ} {b : ℂ}
    (A : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun z => A z i j))
    (h0 : A 0 = b • E) (hb : b ≠ 0) (he : E.IsHermitian)
    (hs : ∀ z, E * A z = A z)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ∃ c : ℂ, (A z)ᴴ * A z = c • E) :
    ∃ c : ℂ, A 1 = c • E := by
  let F := fun z => b⁻¹ • A z
  have hf (i j) : Differentiable ℂ (fun z => F z i j) := by
    simp only [F, Matrix.smul_apply, smul_eq_mul]
    exact (differentiable_const _).mul (hA i j)
  have hf0 : F 0 = E := by simp only [F, h0, inv_smul_smul₀ hb]
  have hfs (z) : E * F z = F z := by simp only [F, Matrix.mul_smul, hs]
  have hfg : ∀ᶠ z in 𝓝 (0:ℂ), ∃ c : ℂ, (F z)ᴴ * F z = c • E := by
    filter_upwards [h] with z hz
    obtain ⟨c, hc⟩ := hz
    refine ⟨star (b⁻¹) * b⁻¹ * c, ?_⟩
    unfold F
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul, smul_smul]
  obtain ⟨c, hc⟩ := polar_scalar F hf hf0 he hfs hfg
  refine ⟨b * c, ?_⟩
  rw [← smul_smul, ← hc]
  exact (smul_inv_smul₀ hb (A 1)).symm

end QuantumCommon
