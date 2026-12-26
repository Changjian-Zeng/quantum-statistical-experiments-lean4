import QuantumCommon.PulseReturnPair

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology Real
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem pulse_matrix_analytic {B : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun x => B x i j) t) : AnalyticAt ℝ B t := by
  let L : (ι → ι → ℂ) →L[ℝ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have h₁ (i : ι) : AnalyticAt ℝ (fun x j => B x i j) t :=
    AnalyticAt.pi (f := fun j x => B x i j) (h i)
  have h₂ : AnalyticAt ℝ (fun x i j => B x i j) t :=
    AnalyticAt.pi (f := fun i x j => B x i j) h₁
  exact (L.analyticAt _).comp h₂

theorem pulse_pair_analytic {B : ℝ → PulseSpace ι κ} {t : ℝ}
    (h₁ : ∀ i j, AnalyticAt ℝ (fun x => (B x).1 i j) t)
    (h₂ : ∀ i j, AnalyticAt ℝ (fun x => (B x).2 i j) t) : AnalyticAt ℝ B t :=
  (pulse_matrix_analytic (B := fun x => (B x).1) h₁).prod
    (pulse_matrix_analytic (B := fun x => (B x).2) h₂)

theorem pulse_exp_limit :
    Tendsto (fun t : ℝ => exp (-π*t/2)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp ?_,?_⟩
  · have h := tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (show 0 < π/2 by positivity) tendsto_id)
    apply h.congr'
    exact Eventually.of_forall fun t => by simp only [Function.comp_apply,id_eq]; ring
  · exact Eventually.of_forall fun t => Real.exp_ne_zero _

theorem pulse_return_entries (A : StarSubalgebra ℂ (PulseSpace ι κ))
    (U V B F : ℝ → PulseSpace ι κ)
    (hU : ∀ s t, U (s+t) = U s * U t) (hV : ∀ s t, V (s+t) = V s * V t)
    (hu : ∀ s, star (U s) * U s = 1) (hv : ∀ s, star (V s) * V s = 1)
    (h₁ : ∀ i j, AnalyticOnNhd ℝ (fun x => (B x).1 i j) Set.univ)
    (h₂ : ∀ i j, AnalyticOnNhd ℝ (fun x => (B x).2 i j) Set.univ)
    (hf₁ : ∀ i j, AnalyticAt ℝ (fun x => (F x).1 i j) 0)
    (hf₂ : ∀ i j, AnalyticAt ℝ (fun x => (F x).2 i j) 0)
    (he : ∀ᶠ t in atTop, B t = F (exp (-π*t/2)))
    (hm : ∀ᶠ t in atTop, U t * B t * V t ∈ A) :
    ∀ s t, U s * B t * V s ∈ A :=
  pulse_return A U V B F _ hU hV hu hv
    (fun t ht => pulse_pair_analytic (fun i j => h₁ i j t ht) (fun i j => h₂ i j t ht))
    (pulse_pair_analytic hf₁ hf₂) pulse_exp_limit he hm

end QuantumCommon
