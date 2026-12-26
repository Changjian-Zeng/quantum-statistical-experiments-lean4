import QuantumCommon.AltHellySep
import QuantumCommon.AltHellyCoords

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- The prescribed output determines the missing input entry, and the
    partial trace then determines the missing output entry. -/
theorem altDomain_reduced_injective (u : WinFace X) (v : WinFace Y) (i : u.W) (j : v.W) :
    Set.InjOn (reducedChoi i j) (altDomain u v) := by
  intro C hc D hd h
  have he : ∀ a b : u.W, ∀ k l : v.W, (a,b) ≠ (i,i) → (k,l) ≠ (j,j) →
      C (a,k) (b,l) = D (a,k) (b,l) :=
    fun _ _ _ _ => reducedChoi_entry hc.1.1 hd.1.1 h
  have ha (k l : v.W) (hk : (k,l) ≠ (j,j)) :
      C (i,k) (i,l) = D (i,k) (i,l) := by
    have hs := congrArg (fun M : Sq v.W => M k l)
      (hc.2.2.1.trans hd.2.2.1.symm)
    change ∑ a, ∑ b, u.core a b * C (a,k) (b,l) =
      ∑ a, ∑ b, u.core a b * D (a,k) (b,l) at hs
    have hs' := omitted_term_eq i hs (by
      intro a hne
      apply Finset.sum_congr rfl
      intro b _
      rw [he a b k l (fun e => hne (congrArg Prod.fst e)) hk])
    have hne : u.core i i ≠ 0 := u.corePos.diag_pos.ne'
    apply mul_left_cancel₀ hne
    refine omitted_term_eq i hs' ?_
    intro b hb
    rw [he i b k l (fun e => hb (congrArg Prod.snd e)) hk]
  have hall (a b : u.W) (k l : v.W) (hk : (k,l) ≠ (j,j)) :
      C (a,k) (b,l) = D (a,k) (b,l) := by
    by_cases hab : (a,b) = (i,i)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
      exact ha k l hk
    exact he a b k l hab hk
  ext ⟨a,k⟩ ⟨b,l⟩ : 1
  by_cases hkl : (k,l) = (j,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkl
    refine omitted_term_eq (f := fun t => C (a,t) (b,t)) (g := fun t => D (a,t) (b,t)) _
      ((hc.2.1 a b).trans (hd.2.1 a b).symm) ?_
    exact fun t ht => hall a b t t (fun e => ht (congrArg Prod.fst e))
  exact hall a b k l hkl

/-- A uniform strict certificate with a dimension bound accounting for
    both the partial trace and the prescribed output. -/
theorem altDomain_bounded_separation (u : WinFace X) (v : WinFace Y)
    {S : Type} {f : S → Sq (u.W × v.W) → ℝ}
    (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y)
    (hn : ¬ ∃ x ∈ altDomain u v, ∀ i, 0 ≤ f i x) :
    ∃ T : Finset S, T.card ≤ altDim u.W v.W ∧
      ∃ w : S → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ altDomain u v, (∑ i ∈ T, w i * f i x) ≤ -ε := by
  obtain ⟨i⟩ := u.nw
  obtain ⟨j⟩ := v.nw
  obtain ⟨T,hT,ht⟩ := affine_image_separation (reducedChoi i j)
    (altDomain_reduced_injective u v i j) (altDomain_compact u v)
    (altDomain_convex u v) hf ha hn
  rw [Module.finrank_pi, Fintype.card_prod, reducedPairs_card, reducedPairs_card] at hT
  exact ⟨T,hT,ht⟩

end QuantumCommon
