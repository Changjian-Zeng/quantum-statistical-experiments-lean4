import QuantumCommon.SynthesisCore

/-! Common support implies all intersection and inclusion tests.
The converse only requires faithfulness of the source. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι ο τ : Type} [Fintype ι] [Fintype ο] [DecidableEq ο]
  {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem state_range_nonzero {A : Matrix ο ο ℂ} (ha : IsQuantumState A) :
    ∃ v, v ∈ LinearMap.range A.mulVecLin ∧ v ≠ 0 := by
  by_contra! h
  have hz : A = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    exact h _ ⟨_, rfl⟩
  have ht := ha.2
  rw [hz,Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- An empty active set allows any nonzero vector in the target space. -/
theorem common_nonzero [Nonempty ο] (hy : ∀ i, IsQuantumState (Y i))
    (h : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) :
    ∃ v, (∀ i, v ∈ LinearMap.range (Y i).mulVecLin) ∧ v ≠ 0 := by
  cases isEmpty_or_nonempty τ with
  | inl _ => exact ⟨1, fun i => isEmptyElim i, one_ne_zero⟩
  | inr hτ =>
    obtain ⟨i⟩ := hτ
    obtain ⟨v,hv,hne⟩ := state_range_nonzero (hy i)
    exact ⟨v,fun j => (h i j) ▸ hv,hne⟩

theorem tests_of_common_range [Nonempty ο] (hy : ∀ i, IsQuantumState (Y i))
    (he : ∀ i j, X i = X j → Y i = Y j)
    (h : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) :
    SupportTests X Y := by
  obtain ⟨v,hv,hne⟩ := common_nonzero hy h
  refine ⟨he, fun i j _ => (h i j).le, fun S T _ => ?_⟩
  exact ⟨v,v,fun i _ => hv i,fun i _ => hv i,
    fun hzero => hne (dotProduct_star_self_eq_zero.mp hzero)⟩

theorem faithful_tests_iff [DecidableEq ι] [Nonempty ο]
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, IsQuantumState (Y i)) :
    SupportTests X Y ↔ (∀ i j, X i = X j → Y i = Y j) ∧
      (∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) :=
  ⟨fun h => ⟨h.1,faithful_common_range hx h⟩,fun h => tests_of_common_range hy h.1 h.2⟩

end QuantumCommon
