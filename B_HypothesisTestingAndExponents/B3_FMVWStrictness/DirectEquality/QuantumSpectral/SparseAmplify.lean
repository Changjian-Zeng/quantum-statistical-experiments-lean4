import QuantumSpectral.PowerPadding
import QuantumSpectral.TrialPowers
import QuantumSpectral.DominanceOrder

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Filter
variable {I : Type} [Fintype I] [Nonempty I] {A : I → Space m} {C : Space m}

theorem sparse_to_max (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (h : SparseTrials A C) : TrialMax A C := by
  intro n f hf
  obtain ⟨i⟩ := ‹Nonempty I›
  by_cases hn : n = 0
  · subst n
    exact ⟨i,(hf.at_zero hc (ha i)).le⟩
  have hp := Nat.pos_of_ne_zero hn
  by_contra! bad
  have pos := lt_of_le_of_lt (hf.nonneg (ha i)) (bad i)
  have tr := positive_trace_of_trial hc hp hf pos
  let u := fun j => f (A j) / f C
  let v := fun j => (A j).trace.re / C.trace.re
  obtain ⟨ε,he,dec⟩ := padded_decay n hp u v
    (fun j => div_nonneg (hf.nonneg (ha j)) pos.le) (fun j => (div_lt_one pos).mpr (bad j))
    (fun j => div_nonneg (Complex.nonneg_iff.mp (ha j).trace_nonneg).1 tr.le)
  obtain ⟨N,upper,small⟩ := ((h ε he).and_eventually dec).exists
  have gap := upper _ (trial_pad hp hf N)
  have d : 0 < (f C)^(N/n) * C.trace.re^(N%n) := by positivity
  apply small.not_ge
  simp only [u,v,div_pow,div_mul_div_comm,← Finset.sum_div]
  rw [← mul_div_assoc]
  exact (one_le_div d).mpr gap

theorem tensor_dominance (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef) :
    (TrialMax A C ↔ FixedDom A C) ∧ (FixedDom A C ↔ VaryingDom A C) ∧
      (VaryingDom A C ↔ SparseDom A C) ∧ (SparseDom A C ↔ CommonPrior A C) := by
  have l := (fixed_iff_prior ha hc).mpr
  have f : TrialMax A C → FixedDom A C := fun h => l (common_prior_of_max ha hc h)
  have v : FixedDom A C → VaryingDom A C := by
    rintro ⟨w,hw,e⟩ n
    exact ⟨w,hw,e n⟩
  have s := varying_sparse ha hc
  have b : SparseDom A C → TrialMax A C := fun h =>
    sparse_to_max ha hc ((sparse_iff_trials ha hc).mp h)
  exact ⟨⟨f,b ∘ s ∘ v⟩,⟨v,f ∘ b ∘ s⟩,⟨s,v ∘ f ∘ b⟩,
    ⟨common_prior_of_max ha hc ∘ b,s ∘ v ∘ l⟩⟩

end QuantumSpectral
