import QuantumCommon.IndexEntireFrameReduce
import QuantumCommon.IndexEntireFrameWordPauli

/-! Equivalence of common-overlap and faithful auxiliaries for inputs
with one support. The obstruction to transposition holds for either policy. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem indexCovered_iff_faithful [Fintype τ] [Nonempty τ] (hx : ∀ i, IsQuantumState (X i))
    (hs : ∀ i j, supportedIn (X i) (X j)) (hy : ∀ i, IsQuantumState (Y i)) :
    indexCovered X Y n m ↔
      ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
        (∀ i, State (D i)) ∧ fixedBlocks X Y D n m := by
  constructor
  · rintro (h | ⟨K,f,d,D,hd,hc,h⟩)
    · exact ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun _ => ⟨PosDef.one,by simp⟩,
        exact_kron h (exact_id (fun _ => (1 : Sq Unit)))⟩
    · obtain ⟨u⟩ := ‹Nonempty τ›
      obtain ⟨H,g,e,a,Z,hz,_,hZ⟩ := index_common_reduce u hd hc
      exact ⟨H,g,e,Z,hz,hZ hx hs hy h⟩
  · rintro ⟨K,f,d,D,hd,h⟩
    have hv : ∀ i, IsQuantumState (D i) := fun i => ⟨(hd i).1.posSemidef,(hd i).2⟩
    exact Or.inr ⟨K,f,d,D,hv,indexCommon_faithful hv (fun i => (hd i).1),h⟩

theorem indexState_supported (hx : ∀ i, State (X i)) (i j : τ) :
    supportedIn (X i) (X j) := by
  apply domain_of_range (hx i).1.posSemidef (hx j).1.posSemidef
  have he : LinearMap.range (X j).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hx j).1.isUnit)
  rw [he]
  exact le_top

theorem indexPauli_no_larger_covered (hn : 0 < n) (hm : n ≤ m) :
    ¬ indexCovered indexPauli (fun j => (indexPauli j)ᵀ) n m ∧
    ¬ indexCovered (fun j => (indexPauli j)ᵀ) indexPauli n m := by
  have v {Z : Fin 4 → Sq (Fin 2)} (hz : ∀ i, State (Z i)) (i : Fin 4) :
      IsQuantumState (Z i) := ⟨(hz i).1.posSemidef,(hz i).2⟩
  have hx := v indexPauli_state
  have hy := v indexPauli_transpose_state
  rw [indexCovered_iff_faithful hx (indexState_supported indexPauli_state) hy,
    indexCovered_iff_faithful hy (indexState_supported indexPauli_transpose_state) hx]
  constructor
  · rintro ⟨K,f,d,D,hd,h⟩
    exact (indexPauli_no_larger_fixed (D := D) (fun i => ⟨(hd i).1.posSemidef,(hd i).2⟩)
      (indexState_supported hd) hn hm).1 h
  · rintro ⟨K,f,d,D,hd,h⟩
    exact (indexPauli_no_larger_fixed (D := D) (fun i => ⟨(hd i).1.posSemidef,(hd i).2⟩)
      (indexState_supported hd) hn hm).2 h

theorem indexPauli_covered_separation :
    let X := indexPauli
    let Y := fun j => (X j)ᵀ
    (∀ i, State (X i)) ∧ (∀ i, State (Y i)) ∧ ¬ Commute (X 1) (X 2) ∧
      (∀ n, IndexAligned X Y n n) ∧
      ∀ p q : ℕ, 0 < p → 0 < q → ¬ (indexCovered X Y q p ∧ indexCovered Y X p q) := by
  refine ⟨indexPauli_state, indexPauli_transpose_state, indexPauli_noncommuting,
    indexAligned_transpose _, ?_⟩
  intro p q hp hq h
  rcases le_total q p with hle | hle
  · exact (indexPauli_no_larger_covered hq hle).1 h.1
  · exact (indexPauli_no_larger_covered hp hle).2 h.2

end QuantumCommon
