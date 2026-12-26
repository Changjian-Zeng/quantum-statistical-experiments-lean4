import QuantumCommon.IndexEntireFrameTranspose
import QuantumCommon.MeanDualSeparation

/-! A faithful pair for which all nested mean traces agree in both orientations,
but there is no common physical channel in either direction. -/
namespace QuantumCommon
open QCert Matrix QuantumUnified QuantumUnified.CircleTranspose
open scoped ComplexOrder

theorem indexPath_pair_obstruction :
    ∃ X : Fin 2 → Sq (Fin 3), let Y := fun j => (X j)ᵀ
      (∀ i, State (X i)) ∧ (∀ i, State (Y i)) ∧ ¬ Commute (X 0) (X 1) ∧
      (∀ i l M N, IndexPath X i l M → IndexPath Y i l N → M.trace = N.trace) ∧
      ¬ Exact X Y ∧ ¬ Exact Y X := by
  obtain ⟨hx,hy,_,_,_,_,hf,hg⟩ := mean_dual_separation.2
  refine ⟨q13GaussianExp,hx,hy,?_,fun _ _ _ _ h g => indexPath_transpose_trace h g,hf,hg⟩
  intro h
  have hc := q13_chiral_commutator_cube.2.1
  have e : q13StateZ0 * q13StateZ1 = q13StateZ1 * q13StateZ0 := h.eq
  exact hc (by rw [e, sub_self, zero_pow (by decide : 3 ≠ 0), trace_zero])

end QuantumCommon
