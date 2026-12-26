import PairedGram

noncomputable section
namespace PairedColumns
open Module Finset InnerProductSpace ContinuousLinearMap GroupSampling GramRemainder GramContinuation
open scoped InnerProductSpace

variable {I J D L M H E : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype L] [Fintype M]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {u : I → H} {v : J → H} {A : D → I → E} {B : D → J → E} {p : L → E} {q : M → E}

theorem paired_columns {k : ℕ} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (ha : SideBound A 1) (hb : SideBound B 1)
    (cross : ∀ i j, ∑ d, ⟪A d i,B d j⟫_ℂ = ⟪u i,v j⟫_ℂ)
    (width : ∀ d, imageWidth (A d) (B d) ≤ k)
    (hp : ∑ l, ‖p l‖^2 = 1) (hq : ∑ r, ‖q r‖^2 = 1) :
    ∃ K : (D ⊕ (I × L) ⊕ (J × M)) ⊕ Fin (finrank ℂ H) → H →L[ℂ] E,
      (∀ z, finrank ℂ (LinearMap.range (K z).toLinearMap) ≤ max 1 k) ∧
      (∑ z, (adjoint (K z)).comp (K z) = 1) ∧
      (∀ i, ∑ z, rankOne ℂ (K z (u i)) (K z (u i)) =
        (∑ d, rankOne ℂ (A d i) (A d i)) +
        ((1 - ∑ d, ‖A d i‖^2 : ℝ) : ℂ) • ∑ l, rankOne ℂ (p l) (p l)) ∧
      (∀ j, ∑ z, rankOne ℂ (K z (v j)) (K z (v j)) =
        (∑ d, rankOne ℂ (B d j) (B d j)) +
        ((1 - ∑ d, ‖B d j‖^2 : ℝ) : ℂ) • ∑ r, rankOne ℂ (q r) (q r)) := by
  classical
  have : Nontrivial E := by
    rcases subsingleton_or_nontrivial E with h|h
    · have z (l) : p l = 0 := Subsingleton.elim _ _
      simp [z] at hp
    exact h
  obtain ⟨U,l,rl,el⟩ := gram_remainder ha hp
  obtain ⟨V,r,rr,er⟩ := gram_remainder hb hq
  have g := pair_inner
    (fun i j => (l i j).trans (orthonormal_iff_ite.mp hu i j).symm)
    (fun i j => (r i j).trans (orthonormal_iff_ite.mp hv i j).symm) cross
  obtain ⟨K,_,_,rank,_,tp,out⟩ := continue_gram g (pair_rank width rl rr)
  refine ⟨K,?_,tp,?_,?_⟩
  · simpa [← max_assoc] using rank
  · intro i
    exact (out (Sum.inl i)).trans ((pair_left A B U V i).trans (by rw [el]))
  · intro j
    exact (out (Sum.inr j)).trans ((pair_right A B U V j).trans (by rw [er]))

end PairedColumns
