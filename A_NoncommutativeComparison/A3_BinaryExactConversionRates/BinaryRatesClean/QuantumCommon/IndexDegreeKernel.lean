import QuantumErasure.Stochastic
import QuantumCommon.Pairs
import QuantumCommon.BinaryPTP

/-! Conditional resampling on each level set implements a single physical channel. -/
noncomputable section
namespace QuantumCommon
open BlockDiagMemory
variable {ι κ β : Type} [Fintype ι] [Fintype κ] [DecidableEq β]

private theorem indexFiber_pos (w : ι → ℝ) (a : ι → β) (hw : ∀ i, 0 < w i) (j : ι) :
    0 < ∑ i with a i = a j, w i :=
  Finset.sum_pos (fun i _ => hw i) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- The kernel is independent of the function used to reweight each fiber. -/
theorem indexDegree_kernel (w : ι → ℝ) (a : ι → β) (v : κ → ℝ) (b : κ → β)
    (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j)
    (h : ∀ x, (∑ i with a i = x, w i) = ∑ j with b j = x, v j) :
    ∃ K : κ → ι → ℝ, (∀ j i, 0 ≤ K j i) ∧ (∀ i, ∑ j, K j i = 1) ∧
      ∀ (f : β → ℝ) (j : κ), ∑ i, K j i * (w i * f (a i)) = v j * f (b j) := by
  let M := fun x => ∑ i with a i = x, w i
  let K := fun j i => if b j = a i then v j / M (a i) else 0
  refine ⟨K, ?_, ?_, ?_⟩
  · intro j i
    unfold K
    split
    · exact div_nonneg (hv j).le (indexFiber_pos w a hw i).le
    · exact le_rfl
  · intro i
    unfold K
    rw [← Finset.sum_filter, ← Finset.sum_div, ← h]
    exact div_self (indexFiber_pos w a hw i).ne'
  · intro f j
    have hpos : 0 < M (b j) := by
      unfold M
      rw [h]
      exact indexFiber_pos v b hv j
    calc
      _ = ∑ i with a i = b j, (v j / M (b j)) * (w i * f (b j)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : a i = b j
        · simp only [K, hi, ite_true]
        · simp only [K, ite_eq_right hi, ite_eq_right (Ne.symm hi), zero_mul]
      _ = v j * f (b j) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
        exact congrArg (· * f (b j)) (div_mul_cancel₀ (v j) hpos.ne')

variable [DecidableEq ι] [DecidableEq κ]

/-- One channel works simultaneously for every reweighting of the shared label. -/
theorem indexDegree_channel (w : ι → ℝ) (a : ι → β) (v : κ → ℝ) (b : κ → β)
    (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j)
    (h : ∀ x, (∑ i with a i = x, w i) = ∑ j with b j = x, v j) :
    ∃ Φ : CPTPMap ι κ, ∀ f : β → ℝ,
      Φ.apply (diagLaw (fun i => w i * f (a i))) = diagLaw (fun j => v j * f (b j)) := by
  obtain ⟨K,hK,hS,hf⟩ := indexDegree_kernel w a v b hw hv h
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel K hK hS
  refine ⟨Φ,fun f => ?_⟩
  simpa only [diagLaw,hf] using hΦ (fun i => w i * f (a i))

end QuantumCommon
