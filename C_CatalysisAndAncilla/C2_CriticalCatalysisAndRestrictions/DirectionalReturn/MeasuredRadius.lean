import MeasurementBlocks
import MeasurementTail
import RadiusReturn

noncomputable section
namespace MeasuredRadius
open Matrix Real QuantumFlags BlockDiagMemory FlagCriteria.Radius QuantumCommon
open scoped Kronecker

/-- Finite measurement comparison and concentration bounds for every admissible
quantum register, with its root fidelity written in terms of information. -/
theorem channel_test {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {p q : I → ℝ} {u v : O → ℝ} {l : ℝ} {k : ℕ} {K : Register k}
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hk : PairwiseAux K) (Φ : CPTPMap (I × Fin k) (O × Fin k))
    (e : Φ.apply (labelState p ⊗ₖ K 0) = labelState u ⊗ₖ K 0)
    (f : Φ.apply (labelState q ⊗ₖ K 1) = labelState v ⊗ₖ K 1) :
    let g := fun t => G l t (K 0) (K 1)
    (∀ t, 0 ≤ g t) ∧
    (∀ a : ℝ, 0 ≤ a → exp (-l*a)*(exp (-information K) - 2*exp (-a/2)) ≤ g 0) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ exp (-l*(t-s))*g s + exp (-s/2)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → g (-t) ≤ exp (-l*(t-s))*g (-s) + exp (-s/2)) ∧
    ∀ t : ℝ, (∑ i, sqrt (p i*q i)*g (t-log (p i/q i))) ≤
      ∑ i, sqrt (u i*v i)*g (t-log (u i/v i)) := by
  have hP := hk.2.1 0
  have hQ := hk.2.1 1
  refine ⟨fun _ => G_nonneg _ _ _ _,?_,fun _ _ hs hst => G_right hl hs hst hP hQ,
    fun _ _ hs hst => G_left hl hs hst hP hQ,blocks_le hl hl' hp hq hu hv hP hQ Φ e f⟩
  intro a ha
  rw [information,neg_neg,exp_log (fidelity_range hk).1]
  exact G_zero hl ha hP hQ

end MeasuredRadius

#print axioms MeasuredRadius.channel_test
