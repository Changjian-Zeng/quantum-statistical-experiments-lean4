import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Polarization of a matrix-valued entire curve using one-variable
analytic continuation along the real and imaginary directions. -/
namespace QuantumCommon
open Filter Topology ComplexConjugate Matrix

private theorem polar_reflect {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z : ℂ => conj (f (conj z))) := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_conj.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  intro z
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hf (conj z)).hasDerivAt
  apply HasDerivAt.differentiableAt (f' := conj (deriv f (conj z)))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [Function.comp_def,smul_eq_mul] using
    (Complex.continuous_conj.tendsto _).comp (h.comp hc)

private theorem polar_identity {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) : f = g := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently)

variable {n : ℕ} {E : Matrix (Fin n) (Fin n) ℂ}

private theorem polar_extend (hE : E ≠ 0) (F : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hf : ∀ i j, Differentiable ℂ (fun z => F z i j))
    (h : ∀ᶠ t : ℝ in 𝓝 0, ∃ c : ℂ, F t = c • E)
    (z : ℂ) : ∃ c : ℂ, F z = c • E := by
  obtain ⟨a,b,hab⟩ : ∃ a b, E a b ≠ 0 := by
    by_contra! hn
    exact hE (Matrix.ext hn)
  refine ⟨F z a b / E a b,?_⟩
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  have he : (fun w => F w i j) = (fun w => F w a b / E a b * E i j) := by
    apply polar_identity (hf i j) (((hf a b).div_const _).mul_const _)
    filter_upwards [h] with t ht
    obtain ⟨c,hc⟩ := ht
    simp only [hc,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hab]
  exact congrFun he z


private theorem polar_slice (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun z => A z i j))
    (x : ℝ) (i j : Fin n) :
    Differentiable ℂ (fun t : ℂ =>
      ((A ((x : ℂ) + Complex.I * conj t))ᴴ * A ((x : ℂ) + Complex.I * t)) i j) := by
  let f := fun t : ℂ => (x:ℂ) + Complex.I * t
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  apply Differentiable.fun_sum
  intro k _
  exact (polar_reflect ((hA k i).comp hf)).mul ((hA k j).comp hf)

/-- A curve supported on the left by its Hermitian initial value is scalar
relative to that value if its Gram matrix is so on a complex neighborhood. -/
theorem polar_scalar (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun z => A z i j))
    (h0 : A 0 = E) (he : E.IsHermitian)
    (hs : ∀ z, E * A z = A z)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ∃ c : ℂ, (A z)ᴴ * A z = c • E) :
    ∃ c : ℂ, A 1 = c • E := by
  by_cases hE : E = 0
  · refine ⟨0,?_⟩
    have ha := hs 1
    rw [hE, Matrix.zero_mul] at ha
    rw [ha.symm, zero_smul]
  let G := fun z : ℂ => A (z + z)
  have hg (i j) : Differentiable ℂ (fun z => G z i j) :=
    (hA i j).comp (differentiable_id.add differentiable_id)
  have hall : ∀ᶠ x : ℝ in 𝓝 0, ∃ c : ℂ, G x = c • E := by
    have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    filter_upwards [ht.eventually h.eventually_nhds] with x hx
    let F := fun t : ℂ =>
      (A ((x:ℂ) + Complex.I * conj t))ᴴ * A ((x:ℂ) + Complex.I * t)
    have hfx : ∀ᶠ t : ℝ in 𝓝 0, ∃ c : ℂ, F t = c • E := by
      have htc : Tendsto (fun t : ℝ => (x:ℂ) + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 (x:ℂ)) := by
        simpa using (tendsto_const_nhds (x := (x:ℂ))).add
          ((tendsto_const_nhds (x := Complex.I)).mul ht)
      filter_upwards [htc.eventually hx] with t htx
      simpa only [F, Complex.conj_ofReal] using htx
    obtain ⟨c,hc⟩ := polar_extend hE F (polar_slice A hA x) hfx (-(Complex.I * (x:ℂ)))
    have hp : (x:ℂ) + Complex.I * conj (-(Complex.I * (x:ℂ))) = 0 := by
      simp [← mul_assoc, Complex.I_mul_I]
    have hm : (x:ℂ) + Complex.I * (-(Complex.I * (x:ℂ))) = (x:ℂ) + x := by
      simp [← mul_assoc, Complex.I_mul_I]
    refine ⟨c,?_⟩
    simpa only [F, hp, hm, h0, he.eq, hs, G] using hc
  have hhalf : (1:ℂ)/2 + 1/2 = 1 := by ring
  simpa only [G, hhalf] using polar_extend hE G hg hall ((1:ℂ)/2)

end QuantumCommon
