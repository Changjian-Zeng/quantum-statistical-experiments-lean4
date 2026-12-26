import FiniteSymbol

noncomputable section
namespace SphereCalculus
open MvPolynomial SphereMoments MeasureTheory

theorem symbol_integral {D : Type} [Fintype D] [Nonempty D]
    {K : (D → ℂ) → Poly D} (h : Expandable K) : ∃ P, Represents K P := by
  obtain ⟨I,inst,c,V,cont,expansion⟩ := h
  have e (z : D → ℂ) : K z = ∑ i, c i z • V i := by
    simp only [expansion z, C_mul']
  have integrable (i : I) : Integrable (c i) (directions D) :=
    shell_int fun _ _ => (cont i).continuousAt
  refine ⟨∑ i, (∫ z, c i z ∂directions D) • V i, ?_⟩
  intro L
  let A (i : I) : ℂ →L[ℝ] ℝ :=
    (L.comp ((LinearMap.toSpanSingleton ℂ (Poly D) (V i)).restrictScalars ℝ)).toContinuousLinearMap
  have j (i : I) : Integrable (fun z => L (c i z • V i)) (directions D) :=
    (A i).integrable_comp (integrable i)
  simp_rw [e, map_sum]
  rw [integral_finsetSum _ (fun i _ => j i)]
  exact Finset.sum_congr rfl fun i _ => ((A i).integral_comp_comm (integrable i)).symm

end SphereCalculus

#print axioms SphereCalculus.symbol_integral
