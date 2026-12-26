import QuantumCommon.SpanPrefix

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]
noncomputable section
variable [Fintype τ] [DecidableEq ι]


/-- A failed target test allows a choice of leading coordinate on which at
least one label is eliminated. Different rank-one terms can eliminate
different labels. The decreasing sum of the two set sizes bounds the depth. -/
theorem adaptive_span (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ)
    (hc : ∀ S T, Crosses X S T → Crosses Y S T)
    (q : ℕ) (hbase : ∀ S T : Set τ, S.ncard + T.ncard ≤ q → Crosses Y S T)
    (n : ℕ) (S T : Set τ) (hcst : S.ncard + T.ncard ≤ n + q)
    (W : Submodule ℂ (Matrix (Fin n → ι) (Fin n → ι) ℂ))
    (hp : ∀ f g,
      Crosses Y (S ∩ ProbeRows (fun i => tensorPowerMat (X i) n) f)
        (T ∩ ProbeRows (fun i => tensorPowerMat (X i) n) g) →
      vecMulVec (star f) g ∈ W) : 1 ∈ W := by
  induction n generalizing S T with
  | zero =>
    exact crossed_one _ W hp (hbase S T (by simpa using hcst))
  | succ n ih =>
    by_cases h : Crosses Y S T
    · exact crossed_one _ W hp h
    rw [← prefixMat_one]
    refine one_of_orthogonal_pair X (mt (hc S T) h) (W.comap (prefixLeft 1)) ?_
    intro f g hfg
    have hcost := prefix_decreases hfg
    refine ih (S ∩ ProbeRows X f) (T ∩ ProbeRows X g) (by omega)
      (W.comap (prefixRight (vecMulVec (star f) g))) ?_
    intro u v huv
    change prefixMat (vecMulVec (star f) g) (vecMulVec (star u) v) ∈ W
    rw [prefixMat_probe]
    apply hp
    apply crosses_weaken huv
    · intro i hi
      have hw := probe_prefix_subset X f u hi.2
      exact ⟨⟨hi.1,hw.1⟩,hw.2⟩
    · intro i hi
      have hw := probe_prefix_subset X g v hi.2
      exact ⟨⟨hi.1,hw.1⟩,hw.2⟩

omit [Fintype τ] [DecidableEq ι] in
theorem crosses_empty_empty [Nonempty ι] (X : τ → Matrix ι ι ℂ) :
    Crosses X ∅ ∅ := by
  rw [crosses_self]
  exact ⟨1,by simp [InCommon],one_ne_zero⟩

theorem support_rowSpan_explicit [Nonempty ι] (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ)
    (hc : ∀ S T, Crosses X S T → Crosses Y S T) (n : ℕ) (hn : 2 * Fintype.card τ ≤ n) :
    (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ∈ RowSpan (fun i => tensorPowerMat (X i) n) Y := by
  refine adaptive_span X Y hc 0 ?_ n Set.univ Set.univ ?_ _ ?_
  · intro S T h
    have hs : S = ∅ := (Set.ncard_eq_zero).mp (by omega)
    have ht : T = ∅ := (Set.ncard_eq_zero).mp (by omega)
    rw [hs,ht]
    exact hc _ _ (crosses_empty_empty X)
  · simpa [Set.ncard_univ,Nat.card_eq_fintype_card,two_mul] using hn
  · intro f g h
    rw [Set.univ_inter,Set.univ_inter] at h
    exact span_of_cross h

theorem support_rowSpan (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ)
    (hc : ∀ S T, Crosses X S T → Crosses Y S T) :
    ∃ b : ℕ, 0 < b ∧ (1 : Matrix (Fin b → ι) (Fin b → ι) ℂ) ∈
      RowSpan (fun i => tensorPowerMat (X i) b) Y := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨1,by decide,?_⟩
    have iz : (1 : Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ) = 0 := by
      ext i; exact isEmptyElim (i 0)
    rw [iz]
    exact Submodule.zero_mem _
  | inr hn =>
    exact ⟨_,Nat.succ_pos _,support_rowSpan_explicit X Y hc _ (Nat.le_succ _)⟩

end
end QuantumCommon

