import QuantumCommon.MeanTotal

/-! Vanishing experiments. Zero signals impose no restrictions beyond
the existence of a channel, which still depends on the two ambient
spaces, even if there are no hypothesis labels. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

theorem mean_zero_exact_iff (I J τ : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Exact (fun _ : τ => (0 : Sq I)) (fun _ => (0 : Sq J)) ↔ (Nonempty J ∨ IsEmpty I) := by
  constructor
  · rintro ⟨T,_⟩
    cases isEmpty_or_nonempty J with
    | inr h => exact Or.inl h
    | inl h =>
      right
      let _ : IsEmpty J := h
      have hk (r : Fin T.krausLen) : T.kraus r = 0 := by
        ext j
        exact isEmptyElim j
      have ht := T.trace_preserving
      simp only [hk,Matrix.mul_zero,Finset.sum_const_zero] at ht
      refine ⟨fun i => ?_⟩
      have e := congrArg (fun M : Sq I => M i i) ht
      change (0:ℂ) = (1:Sq I) i i at e
      rw [one_apply_eq] at e
      exact zero_ne_one e
  · rintro (h|h)
    · let _ : Nonempty J := h
      exact ⟨CPTPMap.depolarizing I J,fun _ => CPTPMap.apply_zero _⟩
    · let _ : IsEmpty I := h
      let T : CPTPMap I J := {
        krausLen := 0
        kraus := fun _ => 0
        trace_preserving := by
          ext i
          exact isEmptyElim i }
      exact ⟨T,fun _ => T.apply_zero⟩

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {A : τ → Sq I} {B : τ → Sq J}

omit [Fintype I] [DecidableEq I] in
theorem mean_sum_zero_iff (ha : ∀ i, (A i).PosSemidef) :
    (∑ i, A i) = 0 ↔ ∀ i, A i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (ha i).nonneg)]
  simp only [Finset.mem_univ,forall_true_left]

theorem mean_total_zero_iff (h : Exact A B) (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) : (∑ i, A i) = 0 ↔ (∑ i, B i) = 0 := by
  obtain ⟨T,ht⟩ := h
  have e := T.apply_trace (∑ i, A i)
  rw [mean_sum_apply ht] at e
  rw [← (posSemidef_sum Finset.univ (fun i _ => ha i)).trace_eq_zero_iff,
    ← (posSemidef_sum Finset.univ (fun i _ => hb i)).trace_eq_zero_iff,e]

theorem mean_zero_reverse (h : Exact A B) (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (hz : ∑ i, A i = 0) :
    Exact B A ↔ (Nonempty I ∨ IsEmpty J) := by
  have a : A = fun _ => 0 := funext ((mean_sum_zero_iff ha).mp hz)
  have b : B = fun _ => 0 := funext ((mean_sum_zero_iff hb).mp ((mean_total_zero_iff h ha hb).mp hz))
  rw [a,b]
  exact mean_zero_exact_iff J I τ

theorem mean_moment_zero (ha : ∀ i, (A i).PosSemidef) (hz : ∑ i, A i = 0) :
    meanMoment A = 0 := by
  simp only [meanMoment,meanPair,(mean_sum_zero_iff ha).mp hz,Matrix.mul_zero,Matrix.zero_mul,
    trace_zero,Complex.zero_re,Finset.sum_const_zero]

omit [DecidableEq I] in
theorem mean_moment_compress_zero (V : Matrix I J ℂ) (ha : ∀ i, (A i).PosSemidef)
    (hz : ∑ i, A i = 0) : meanMoment (fun i => Vᴴ * A i * V) = 0 := by
  simp only [meanMoment,meanPair,(mean_sum_zero_iff ha).mp hz,Matrix.mul_zero,Matrix.zero_mul,
    trace_zero,Complex.zero_re,Finset.sum_const_zero]

theorem mean_zero_obstruction (τ : Type) [Fintype τ] :
    let A := fun _ : τ => (0 : Sq Empty)
    let B := fun _ : τ => (0 : Sq Unit)
    Exact A B ∧ meanMoment A = meanMoment B ∧ ¬ Exact B A := by
  intro A B
  refine ⟨(mean_zero_exact_iff Empty Unit τ).mpr (Or.inl inferInstance),?_,?_⟩
  · simp only [A,B,meanMoment,meanPair,Matrix.mul_zero,Matrix.zero_mul,
      trace_zero,Complex.zero_re,Finset.sum_const_zero]
  · intro h
    rcases (mean_zero_exact_iff Unit Empty τ).mp h with h|h
    · obtain ⟨e⟩ := h
      exact e.elim
    · exact h.false ()

end QuantumCommon
