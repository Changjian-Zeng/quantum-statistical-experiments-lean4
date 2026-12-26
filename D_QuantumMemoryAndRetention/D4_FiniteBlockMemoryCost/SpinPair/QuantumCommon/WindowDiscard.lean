import QuantumCommon.WindowDelivery

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {X Y : Matrix (Fin 2) (Fin 2) ℂ} {n m k : ℕ}


theorem window_discard (hx : IsQuantumState X) (hy : IsQuantumState Y)
    {l : ℕ} (hl : l ≤ m) {ε : Bool → ℝ}
    (h : spinOriginal X Y hx hy n m k ε) : spinOriginal X Y hx hy n l k ε := by
  let A (i : Bool) := if i then Y else X
  have ht : ∀ i, (A i).trace = 1 := by
    rintro (_|_)
    · exact hx.2
    · exact hy.2
  obtain ⟨D,hD⟩ := discard_power A ht hl
  obtain ⟨K,hK,he⟩ := (spin_original_iff X Y hx hy n m k ε).mp h
  apply (spin_original_iff X Y hx hy n l k ε).mpr
  refine ⟨D.comp K,?_,?_⟩
  · intro j
    exact (Matrix.rank_mul_le_right _ _).trans (hK _)
  intro i
  rw [CPTPMap.comp_apply]
  have hi := spin_near_map D (he i)
  have hit : D.apply (spinPairInput X Y m i) = spinPairInput X Y l i := hD i
  rw [hit] at hi
  exact hi

theorem window_optimum_mono (hx : IsQuantumState X) (hy : IsQuantumState Y)
    {l : ℕ} (hl : l ≤ m) (hm : m ≤ n) :
    windowOptimum X Y n l ≤ windowOptimum X Y n m :=
  (window_min_iff hx hy (hl.trans hm)).mpr
    (window_discard hx hy hl (window_attained hx hy hm).2.2)

end QuantumCommon
