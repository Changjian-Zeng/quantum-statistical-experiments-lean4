import ActualSites

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory
open scoped Matrix.Norms.L2Operator

variable {d k n m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem trace_family (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hh : ∀ x u, (D x u).IsHermitian)
    (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B) :
    ∃ S : E → LineData d,
      (∀ y u, (S y).P u = NormedSpace.exp (D y u)) ∧
      (∀ x, ∀ᵐ u : ℝ,
        EdgeValues (lineField S x) (stripMatrix (S x).backward)
          (1 + Complex.I * u) ((S x).P u) ∧
        EdgeValues (lineField S x) (stripMatrix (S x).backward)
          (-1 + Complex.I * u) ((S x).P u)⁻¹) ∧
      (∀ x, AnalyticAt ℝ (doubledField (lineField S)) x) ∧
      (∀ y, fderiv ℝ (doubledField (lineField S)) 0 y = ∫ u, rightDensity u • D y u) ∧
      ∀ x y, (∀ u, D y u = 0 ∨ D x u = 0) →
        let F (u : ℝ) := rightDensity u •
          (edgeBackward (S x) u * D y u * (edgeBackward (S x) u)ᴴ)
        Integrable F ∧ fderiv ℝ (doubledField (lineField S)) x y = ∫ u, F u := by
  obtain ⟨S,hs,ha,hd⟩ := density_family D hm hh hb
  exact ⟨S,hs,fun x => (S x).pair.edge_values,ha,hd,off_support_response D hm hb hs⟩

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}

theorem trace_average [NeZero d] [IsProbabilityMeasure μ]
    (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    (S : E → LineData d) (hs : ∀ x u, (S x).P u = NormedSpace.exp (D x u))
    (q : Ω → E) {K : Set Ω} (hk : IsCompact K) (hsupp : ∀ᵐ x ∂μ, x ∈ K)
    (hq : ContinuousOn q K) (U : Ω → LineData k)
    {Φ : CPTPMap (Word d n × Fin k) (Word d m × Fin k)} {ω : Space k}
    (hω : IsFaithfulState ω) (le : m ≤ n)
    (fixed : auxMarginal (Φ.apply (jointState n
      (gibbs (∫ y, doubledField (lineField (S ∘ q)) y ∂μ)) ω)) = ω) :
    let X := ∫ y, doubledField (lineField (S ∘ q)) y ∂μ
    let J := traceDeficit Φ (jointState n (gibbs X) ω) (jointState m (gibbs X) ω)
      (twiceAtZero ∘ realProduct m (lineField (S ∘ q)) (lineField U))
      (twiceAtZero ∘ realProduct n (lineField (S ∘ q)) (lineField U))
    Integrable (doubledField (lineField (S ∘ q))) μ ∧
      Integrable J μ ∧ (∫ y, J y ∂μ) = ((n-m:ℕ):ℝ)*logOffset X := by
  have hc : Continuous (doubledField (lineField S)) := continuous_iff_continuousAt.mpr
    fun x => ((exp_line_response D hm hb hs).1 x).continuousAt
  have hi : IntegrableOn (doubledField (lineField (S ∘ q))) K μ :=
    (hc.comp_continuousOn hq).integrableOn_compact hk
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hi
  exact ⟨hi,line_average (S ∘ q) U hω le hi fixed⟩

end LieMemory
