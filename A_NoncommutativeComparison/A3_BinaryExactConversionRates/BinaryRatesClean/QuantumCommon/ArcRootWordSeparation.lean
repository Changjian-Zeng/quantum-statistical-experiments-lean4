import QuantumCommon.ArcRootWordDiagonal

/-! Even the complete family of relative moments with independent powers,
symmetric quadratic pairings and all nested paths does not determine a
physical channel. A real modular shift distinguishes the same pair. -/
namespace QuantumCommon
open Matrix QCert QuantumUnified QuantumUnified.CircleTranspose
open scoped ComplexOrder
set_option maxHeartbeats 1500000

theorem arcRootWord_obstruction :
    ∃ X : Fin 2 → Sq (Fin 3), let Y := fun i => (X i)ᵀ
      (∀ i, State (X i)) ∧ (∀ i, State (Y i)) ∧ X 0 ≠ X 1 ∧
      (∀ u l, indexWordTrace (X u) X l = indexWordTrace (Y u) Y l) ∧
      (∀ u l, arcRootWordTimed X u l = arcRootWordTimed Y u l) ∧
      (∀ u i j, meanPair (X u) (X i) (X j) = meanPair (Y u) (Y i) (Y j)) ∧
      (∀ n, IndexAligned X Y n n) ∧
      PositiveExact X Y ∧ PositiveExact Y X ∧ ¬ Exact X Y ∧ ¬ Exact Y X ∧
      arcRootWordModular (X 0) (X 1) ≠ arcRootWordModular (Y 0) (Y 1) := by
  obtain ⟨hx,hy,_,_,f,g,hf,hg⟩ := mean_dual_separation.2
  have hv : ∀ i, State (q13GaussianExp i) := hx
  have hc := q13_chiral_commutator_cube.2.1
  have hn : q13StateZ0 ≠ q13StateZ1 := by
    intro e
    rw [e,sub_self,zero_pow (by decide : 3 ≠ 0),trace_zero] at hc
    exact hc rfl
  refine ⟨q13GaussianExp,hv,hy,hn,fun u l => (arcRootWord_equal hv u l).symm,
    fun u l => (arcRootWord_timed hv u l).symm,
    fun u i j => (arcRootWord_pair (hv u).1 _ _).symm,
    indexAligned_transpose _,f,g,hf,hg,?_⟩
  change arcRootWordModular q13StateZ0 q13StateZ1 ≠
    arcRootWordModular q13StateZ0ᵀ q13StateZ1ᵀ
  have h₀ : q13StateZ0.PosDef := (hv 0).1
  rw [q13StateZ0,q13RawP,← diagonal_smul] at hc h₀ ⊢
  rw [diagonal_transpose]
  exact arcRootWord_diagonal h₀ _ hc

end QuantumCommon
