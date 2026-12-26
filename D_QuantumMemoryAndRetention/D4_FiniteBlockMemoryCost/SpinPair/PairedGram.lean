import GramContinuation
import GramRemainder

noncomputable section
namespace PairedColumns
open Module Finset Submodule InnerProductSpace GroupSampling
open scoped InnerProductSpace

variable {I J D L M H E : Type} [Fintype D] [Fintype L] [Fintype M]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {u : I → H} {v : J → H} {A : D → I → E} {B : D → J → E} {U : L → I → E} {V : M → J → E}

def pair (A : D → I → E) (B : D → J → E) (U : L → I → E) (V : M → J → E) :
    D ⊕ L ⊕ M → I ⊕ J → E :=
  Sum.elim (fun d => Sum.elim (A d) (B d))
    (Sum.elim (fun l => Sum.elim (U l) (fun _ => 0)) (fun r => Sum.elim (fun _ => 0) (V r)))

theorem pair_inner
    (left : ∀ i i', (∑ d, ⟪A d i,A d i'⟫_ℂ) + ∑ l, ⟪U l i,U l i'⟫_ℂ = ⟪u i,u i'⟫_ℂ)
    (right : ∀ j j', (∑ d, ⟪B d j,B d j'⟫_ℂ) + ∑ r, ⟪V r j,V r j'⟫_ℂ = ⟪v j,v j'⟫_ℂ)
    (cross : ∀ i j, ∑ d, ⟪A d i,B d j⟫_ℂ = ⟪u i,v j⟫_ℂ) :
    ∀ i j, ∑ z, ⟪pair A B U V z i,pair A B U V z j⟫_ℂ = ⟪Sum.elim u v i,Sum.elim u v j⟫_ℂ := by
  have reverse (j i) : ∑ d, ⟪B d j,A d i⟫_ℂ = ⟪v j,u i⟫_ℂ := by
    simpa only [map_sum,inner_conj_symm] using congrArg (starRingEnd ℂ) (cross i j)
  rintro (i|j) (i'|j') <;> simp [pair,Fintype.sum_sum_type,left,right,cross,reverse]

omit [Fintype D] [Fintype L] [Fintype M] in
theorem pair_rank [FiniteDimensional ℂ E] {k : ℕ}
    (width : ∀ d, imageWidth (A d) (B d) ≤ k)
    (l : ∀ i, finrank ℂ (span ℂ (Set.range (U i))) ≤ 1)
    (r : ∀ j, finrank ℂ (span ℂ (Set.range (V j))) ≤ 1) :
    ∀ z, finrank ℂ (span ℂ (Set.range (pair A B U V z))) ≤ max 1 k := by
  unfold imageWidth at width
  rintro (d|(l'|r'))
  · refine (Submodule.finrank_mono (Submodule.span_mono ?_)).trans
      ((width d).trans (le_max_right _ _))
    rintro _ ⟨i|j,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
  · refine (Submodule.finrank_mono ?_).trans ((l l').trans (le_max_left _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨i|j,rfl⟩
    · exact subset_span ⟨i,rfl⟩
    · exact zero_mem _
  · refine (Submodule.finrank_mono ?_).trans ((r r').trans (le_max_left _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨i|j,rfl⟩
    · exact zero_mem _
    · exact subset_span ⟨j,rfl⟩

theorem pair_left (A : D → I → E) (B : D → J → E) (U : L → I → E) (V : M → J → E) (i : I) :
    ∑ z, rankOne ℂ (pair A B U V z (Sum.inl i)) (pair A B U V z (Sum.inl i)) =
      (∑ d, rankOne ℂ (A d i) (A d i)) + ∑ l, rankOne ℂ (U l i) (U l i) := by
  simp [pair,Fintype.sum_sum_type]

theorem pair_right (A : D → I → E) (B : D → J → E) (U : L → I → E) (V : M → J → E) (j : J) :
    ∑ z, rankOne ℂ (pair A B U V z (Sum.inr j)) (pair A B U V z (Sum.inr j)) =
      (∑ d, rankOne ℂ (B d j) (B d j)) + ∑ r, rankOne ℂ (V r j) (V r j) := by
  simp [pair,Fintype.sum_sum_type]

end PairedColumns
