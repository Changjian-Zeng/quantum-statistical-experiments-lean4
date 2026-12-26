import QuantumCommon.PulseWordRegularNormalize

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Λ : Set ℂ} {A : ℂ → Matrix ι ι ℂ}

theorem pulseRegular.analytic (hA : pulseRegular Λ A) : AnalyticOnNhd ℂ A Λ := by
  intro z hz
  let L : (ι → ι → ℂ) →L[ℂ] Matrix ι ι ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h₁ (i : ι) : AnalyticAt ℂ (fun x j => A x i j) z :=
    AnalyticAt.pi (f := fun j x => A x i j) (fun j => hA.1 i j z hz)
  have h₂ : AnalyticAt ℂ (fun x i j => A x i j) z :=
    AnalyticAt.pi (f := fun i x j => A x i j) h₁
  exact (L.analyticAt _).comp h₂

omit [Fintype ι] [DecidableEq ι] in
theorem pulseRegular.continuous (hA : pulseRegular Λ A) :
    ContinuousOn A (Complex.re ⁻¹' Set.Icc 0 1) := by
  intro z hz
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hA.2.1 i j z hz

theorem pulse_inverse_analytic {B : Matrix ι ι ℂ} (hb : IsUnit B) :
    AnalyticAt ℂ (fun C : Matrix ι ι ℂ => C⁻¹) B := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact analyticAt_inverse (𝕜:=ℂ) hb.unit

theorem pulseRegular.inv (hA : pulseRegular Λ A)
    (hunit : ∀ z ∈ Λ ∪ (Complex.re ⁻¹' Set.Icc 0 1), IsUnit (A z))
    (hb : ∃ M : ℝ, ∀ z ∈ Complex.re ⁻¹' Set.Icc 0 1, ∀ i j, ‖(A z)⁻¹ i j‖ ≤ M) :
    pulseRegular Λ (fun z => (A z)⁻¹) := by
  refine ⟨?_,?_,hb⟩
  · intro i j z hz
    let E := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    have h := pulse_inverse_analytic (hunit z (Or.inl hz))
    exact (E.analyticAt _).comp (h.comp (hA.analytic z hz))
  intro i j z hz
  let E := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h := pulse_inverse_analytic (hunit z (Or.inr hz))
  exact (E.continuous.tendsto _).comp
    (h.continuousAt.tendsto.comp (hA.continuous z hz))

end QuantumCommon
