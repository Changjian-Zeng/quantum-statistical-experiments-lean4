import QuantumCommon.CriticalFamily
import QuantumCommon.CalibSharp
import QuantumCommon.CalibCompactRank
import QuantumCommon.SpanSharpSource
import QuantumCommon.SpanRank
open Module
namespace QuantumCommon
open Matrix BlockDiagMemory

theorem sharp_labels_card (n : ℕ) : Fintype.card (SharpLabels n) = 2 * (n+1) := by
  simp [SharpLabels]

theorem sharp_output_card (n : ℕ) : Fintype.card (SharpOutput n) = n + 2 := by
  simp [SharpOutput]

theorem sharp_rank {n : ℕ} (i : SharpLabels n) :
    finrank ℂ (sharpTarget n i) ≤ n+1 := by
  have ht : sharpTarget n i < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have hm : (Pi.single (some i.2) (1:ℂ) : SharpOutput n → ℂ) ∈ sharpTarget n i := by
      rw [h]
      exact Submodule.mem_top
    change (Pi.single (some i.2) (1:ℂ) : SharpOutput n → ℂ) (some i.2) =
      sharpSlope n i.1 * (Pi.single (some i.2) (1:ℂ) : SharpOutput n → ℂ) none at hm
    simp at hm
  have hl := Submodule.finrank_lt_finrank_of_lt ht
  rw [finrank_top, finrank_pi,sharp_output_card] at hl
  omega

theorem sharp_side_cover (n : ℕ) :
    SharpSide n false ∪ SharpSide n true = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨b,i⟩
  cases b <;> simp [SharpSide]

theorem two_sides_critical {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : SharpLabels n → Submodule ℂ (ι → ℂ)) (hr : ∀ i, R i ≠ ⊥)
    (hi : ∀ {i j}, R i ≤ R j → i = j)
    (hc : ∀ {S U}, SharpCross R S U ↔ ∃ b c, S ⊆ SharpSide n b ∧ U ⊆ SharpSide n c) :
    ∃ (X : SharpLabels n → Matrix ι ι ℂ)
      (Y : SharpLabels n → Matrix (SharpOutput n) (SharpOutput n) ℂ),
      CriticalFamily X Y ∧ (∀ i, (X i).rank = finrank ℂ (R i)) ∧ ∀ i, (Y i).rank ≤ n+1 := by
  have bad : SharpCross R (SharpSide n false) (SharpSide n true) :=
    hc.mpr ⟨false,true,Set.Subset.rfl,Set.Subset.rfl⟩
  have small {S U} (hh : SharpCross R S U) (hne : S ∪ U ≠ Set.univ) :
      SharpCross (sharpTarget n) S U := by
    apply (sharp_target_cross_iff (hc.mp hh)).mpr
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hne (sharp_side_cover n)
    · exact hne ((Set.union_comm _ _).trans (sharp_side_cover n))
  obtain ⟨X,Y,hx,hy,hcrit⟩ := realize_critical R (sharpTarget n) hr (sharp_target_nonzero n)
    hi ⟨_,_,bad,sharp_full_orthogonal n⟩ small
  refine ⟨X,Y,hcrit,fun i => ?_,fun i => ?_⟩
  · rw [Matrix.rank,hx]
  · rw [Matrix.rank,hy]
    exact sharp_rank i

theorem independent_tags_critical (n : ℕ) :
    ∃ (X : SharpLabels n → Matrix (SharpInput n) (SharpInput n) ℂ)
      (Y : SharpLabels n → Matrix (SharpOutput n) (SharpOutput n) ℂ),
      CriticalFamily X Y ∧ ∀ i, (Y i).rank ≤ n+1 := by
  obtain ⟨X,Y,h,_,hr⟩ := two_sides_critical (sharpSource n)
    sharpSource_nonzero sharpSource_le sharpSource_cross
  exact ⟨X,Y,h,hr⟩

/-- Two additional dimensions for the labels suffice, regardless of their number. -/
theorem four_critical (n : ℕ) :
    ∃ (X : SharpLabels n → Matrix (Fin 4) (Fin 4) ℂ)
      (Y : SharpLabels n → Matrix (SharpOutput n) (SharpOutput n) ℂ),
      CriticalFamily X Y ∧ (∀ i, (X i).rank = 2) ∧ ∀ i, (Y i).rank ≤ n+1 := by
  obtain ⟨X,Y,h,hx,hy⟩ := two_sides_critical (compactSource n)
    compactSource_nonzero compactSource_le compactSource_cross
  exact ⟨X,Y,h,fun i => (hx i).trans (compactSource_finrank i),hy⟩

end QuantumCommon
