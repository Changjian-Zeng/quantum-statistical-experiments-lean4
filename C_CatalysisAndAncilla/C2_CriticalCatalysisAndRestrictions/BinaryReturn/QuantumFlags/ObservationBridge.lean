import QuantumFlags.Source
import QuantumFlags.Target
import QuantumFlags.OrderedCounts
import QuantumFlags.DiagonalPerturb

namespace QuantumFlags
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

theorem expanded_margin {E : Type*} [Fintype E]
    (U A B : Matrix (Fin 5 ⊕ E) (Fin 5 ⊕ E) ℂ)
    (hu : U.PosSemidef) (ht : U.trace = 1)
    (diff : U - zeroPad E (target P) = A - B)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ta : A.trace.re ≤ 10*eta) (tb : B.trace.re ≤ 10*eta) :
    Real.log 2 / 3 + eta + 4/15 * entropy P Q + 8/1000000 <
      entropy (fiveObservation U) (fiveObservation (zeroPad E (target Q))) := by
  obtain ⟨h,s,err⟩ := padded_perturbation (target P) (flagged P) (target_diagonal_re P)
    U A B _ hu ht diff ha hb ta tb
  rw [fiveObservation_zeroPad,funext (target_diagonal_re Q)]
  exact tenfold_radius _ h s err

/-- Joint checks at the same rational data. The count coupling has not
yet been lifted to a channel on the full source and target tensor powers. -/
theorem physical_checks :
    sourceLeft.PosDef ∧ sourceLeft.trace = 1 ∧ sourceRight.PosDef ∧ sourceRight.trace = 1 ∧
    sourceLeft * sourceRight ≠ sourceRight * sourceLeft ∧
    (target P).PosDef ∧ (target P).trace = 1 ∧ (target Q).PosDef ∧ (target Q).trace = 1 ∧
    target P * target Q ≠ target Q * target P ∧
    (∀ i, (jointEffect i).PosSemidef) ∧ (∑ i, jointEffect i) = 1 ∧
    (∀ i, trace ((rho ⊗ₖ rho) * jointEffect i) = (P i : ℂ) ∧
          trace ((sigma ⊗ₖ sigma) * jointEffect i) = (Q i : ℂ)) ∧
    (∀ u < 15^29, targetQuantile u ≤ sourceQuantile u) ∧
    (∀ k l, ((Finset.range (15^29)).filter fun u =>
      sourceQuantile u ≤ k ∧ targetQuantile u ≤ l).card = min (sourceCount k) (targetCount l)) ∧
    (∀ u : Fin 5 → ℝ, (∀ i, 0 ≤ u i) → (∑ i, u i) = 1 →
       (∑ i, |u i - flagged P i|) ≤ 2*(10*eta) →
       Real.log 2 / 3 + eta + 4/15 * entropy P Q + 8/1000000 < entropy u (flagged Q)) := by
  obtain ⟨a,b,c₁,d,e⟩ := source_states
  obtain ⟨f,g,h,i⟩ := target_states
  exact ⟨a,b,c₁,d,e,f,g,h,i,target_noncommuting,effect_positive,effects_complete,
    pair_measurement,fun _ hu => ordered_counts hu,joint_quantile_card,tenfold_radius⟩

end QuantumFlags
