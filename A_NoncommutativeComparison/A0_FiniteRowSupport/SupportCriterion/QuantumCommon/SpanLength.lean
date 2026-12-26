import QuantumCommon.SpanAdaptive

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]
noncomputable section
variable [DecidableEq ι]



/-- Endomorphisms acting by right multiplication on a fixed matrix. -/
def rightFactor (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun B := A * B
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

theorem one_of_double_miss (X : τ → Matrix ι ι ℂ)
    (h : ¬ Crosses X Set.univ Set.univ) (W : Submodule ℂ (Matrix ι ι ℂ))
    (hp : ∀ f g, ProbeRows X f ≠ Set.univ → ProbeRows X g ≠ Set.univ →
      vecMulVec (star f) g ∈ W) : 1 ∈ W := by
  have hl : ¬ Crosses X Set.univ ∅ := fun he => h ((crosses_empty X _).mp he)
  have hr : ¬ Crosses X ∅ Set.univ := by
    rintro ⟨u,v,_,hv,hn⟩
    apply h
    rw [crosses_self]
    exact ⟨v,hv,fun he => hn (by simp [he])⟩
  refine one_of_orthogonal_pair X hl W ?_
  intro f g hfg
  have hf : ProbeRows X f ≠ Set.univ := by
    rcases hfg with h1 | h2
    · exact fun he => h1 (le_of_eq he.symm)
    · exact (h2 (Set.empty_subset _)).elim
  have hm := one_of_orthogonal_pair X hr
    (W.comap (rightFactor (vecMulVec (star f) g))) (by
      intro u v huv
      have hv : ProbeRows X v ≠ Set.univ := by
        rcases huv with h1 | h2
        · exact (h1 (Set.empty_subset _)).elim
        · exact fun he => h2 (le_of_eq he.symm)
      change vecMulVec (star f) g * vecMulVec (star u) v ∈ W
      rw [vecMulVec_mul_vecMulVec,vecMulVec_smul]
      exact W.smul_mem _ (hp f v hf hv))
  change vecMulVec (star f) g * 1 ∈ W at hm
  rwa [Matrix.mul_one] at hm

omit [DecidableEq ι] in
theorem crosses_singleton [Nonempty ι] (X : τ → Matrix ι ι ℂ)
    (hx : ∀ i, X i ≠ 0) (S T : Set τ) (h : S.ncard + T.ncard ≤ 1)
    [Finite τ] : Crosses X S T := by
  classical
  have hu : (S ∪ T).ncard ≤ 1 := (Set.ncard_union_le _ _).trans h
  suffices hst : Crosses X (S ∪ T) (S ∪ T) from
    crosses_weaken hst Set.subset_union_left Set.subset_union_right
  rw [crosses_self]
  rcases Set.eq_empty_or_nonempty (S ∪ T) with hem | ⟨i,hi⟩
  · rw [hem]
    exact ⟨1, by simp [InCommon],one_ne_zero⟩
  · have hn : ∃ j, (X i) *ᵥ (Pi.single j 1) ≠ 0 := by
      by_contra! hall
      exact hx i (by ext k j; simpa [mulVec_single_one] using congrFun (hall j) k)
    obtain ⟨j,hj⟩ := hn
    refine ⟨_,?_,hj⟩
    intro k hk
    have he : k = i := (Set.ncard_le_one_iff_subsingleton.mp hu) hk hi
    rw [he]
    exact ⟨_,rfl⟩

/-- For nonzero source rows, at most 2h−2 input copies are needed to span
the identity when h ≥ 2. The creation of a trace-preserving channel from
this span can still require more copies. -/
theorem support_rowSpan_short [Nonempty ι] [Fintype τ]
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hx : ∀ i, X i ≠ 0)
    (hc : ∀ S T, Crosses X S T → Crosses Y S T)
    {n : ℕ} (hn : 2 * Fintype.card τ ≤ n + 3) :
    (1 : Matrix (Fin (n+1) → ι) (Fin (n+1) → ι) ℂ) ∈
      RowSpan (fun i => tensorPowerMat (X i) (n+1)) Y := by
  let W := RowSpan (fun i => tensorPowerMat (X i) (n+1)) Y
  change 1 ∈ W
  by_cases h : Crosses X Set.univ Set.univ
  · apply crossed_one (fun i => tensorPowerMat (X i) (n+1)) W _ (hc _ _ h)
    intro f g hp
    rw [Set.univ_inter,Set.univ_inter] at hp
    exact span_of_cross hp
  rw [← prefixMat_one]
  refine one_of_double_miss X h (W.comap (prefixLeft 1)) ?_
  intro f g hf hg
  have ha := Set.ncard_lt_card hf
  have hb := Set.ncard_lt_card hg
  rw [Nat.card_eq_fintype_card] at ha hb
  refine adaptive_span X Y hc 1 (fun S T hl => hc _ _ (crosses_singleton X hx S T hl)) n
    (ProbeRows X f) (ProbeRows X g) (by omega)
    (W.comap (prefixRight (vecMulVec (star f) g))) ?_
  intro u v huv
  change prefixMat (vecMulVec (star f) g) (vecMulVec (star u) v) ∈ W
  rw [prefixMat_probe]
  exact span_of_cross (crosses_weaken huv (probe_prefix_subset X f u)
    (probe_prefix_subset X g v))

theorem support_rowSpan_twice [Nonempty ι] [Fintype τ]
    (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hx : ∀ i, X i ≠ 0)
    (hc : ∀ S T, Crosses X S T → Crosses Y S T) (hh : 2 ≤ Fintype.card τ) :
    (1 : Matrix (Fin (2 * Fintype.card τ - 2) → ι) (Fin (2 * Fintype.card τ - 2) → ι) ℂ) ∈
      RowSpan (fun i => tensorPowerMat (X i) (2 * Fintype.card τ - 2)) Y := by
  have he : 2 * Fintype.card τ - 2 = (2 * Fintype.card τ - 3) + 1 := by omega
  rw [he]
  exact support_rowSpan_short X Y hx hc (by omega)

end
end QuantumCommon

