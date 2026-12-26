import QuantumCommon.ArcConclusion
import QuantumCommon.Operational
import QuantumCommon.SpinConflict

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real

theorem window_exact (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) {n m : ℕ} (hmn : m ≤ n)
    {ε : Bool → ℝ} (hε : ∀ i, 0 ≤ ε i) :
    spinOriginal X Y hx hy n m (m+1) ε := by
  let A (i : Bool) := if i then Y else X
  have ht : ∀ i, (A i).trace = 1 := by
    rintro (_|_)
    · exact hx.2
    · exact hy.2
  obtain ⟨K,hK⟩ := discard_power A ht hmn
  have hs : spinTask (Fintype.card (Fin m → Fin 2)) (spinPairInput X Y n)
      (spinPairInput X Y m) ε := by
    refine ⟨K,fun j => Matrix.rank_le_card_height _,?_⟩
    intro i
    change spinNear (K.apply (tensorPowerMat (A i) n)) (tensorPowerMat (A i) m) _
    rw [hK i]
    obtain ⟨ha,hb,hc⟩ := spin_zero_self (tensorPowerMat (A i) m)
    exact ⟨ha,hb,hc.trans (hε i)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := spin_pair_decision X Y hx hy
  obtain ⟨r,L,_,hf,he⟩ := (h n m _ ε).mp ((spin_original_iff X Y hx hy _ _ _ ε).mpr hs)
  apply (h n m _ ε).mpr
  refine ⟨r,L,?_,hf,he⟩
  intro b t j
  refine (Matrix.rank_le_card_height _).trans ?_
  rw [Fintype.card_fin]
  omega

theorem window_feasible (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hx : IsQuantumState X) (hy : IsQuantumState Y) {n m : ℕ} (hmn : m ≤ n) :
    spinOriginal X Y hx hy n m (m+1) (fun _ => exp (-(n:ℝ)*arcRadius X Y)) :=
  window_exact X Y hx hy hmn (fun _ => (exp_pos _).le)

end QuantumCommon
