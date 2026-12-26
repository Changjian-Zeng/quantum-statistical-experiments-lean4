import QuantumCommon.JdRepairCross
import QuantumCommon.JdRepairWeight
import QuantumCommon.JdDiag

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {I O : Type} {δ : Fin 2 → Type} [∀ i, DecidableEq (δ i)]
    [Fintype I] [Fintype O] [∀ i, Fintype (δ i)] [DecidableEq I] [DecidableEq O] [Nonempty O]

/-- Joint spectral columns with exact cross terms and two aggregate allowances. -/
theorem jdRepair_columns (A : Matrix I (Σ i, δ i) ℂ) (p : (i : Fin 2) → δ i → ℂ)
    (Y : Fin 2 → Matrix O O ℂ) (U : Fin 2 → δ 0 × δ 1 → O → ℂ)
    (ha : ∀ i, (columns A i)ᴴ * columns A i = 1)
    (hx : ∀ i, (columns A i * diagonal (p i) * (columns A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (hc : ∀ e, star (U 0 e) ⬝ᵥ U 1 e = (Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩)
    (hb : ∀ i (x : δ i), (∑ e, if x = jdRepairEnd δ i e then
      star (U i e) ⬝ᵥ U i e else 0) ≤ 1)
    (hz : ∀ i, (∑ e, p i (jdRepairEnd δ i e) • vecProj (U i e)) ≤ Y i) :
    Exact (fun i => columns A i * diagonal (p i) * (columns A i)ᴴ) Y := by
  refine jdDiag_exact A (fun i => diagonal (p i)) Y (jdRepairColumn (jdRepairEnd δ) U)
    hx hy (jdRepair_cross A U hc) (fun i => jdRepair_colPos _ U A i (ha i) (hb i)) ?_
  intro i
  simp only [jdRepair_colOut]
  exact (sub_nonneg.mpr (hz i)).posSemidef

/-- One column per spectral edge. Shrinking only the second endpoint suffices. -/
theorem jdRepair_edge (A : Matrix I (Σ i, δ i) ℂ) (p : (i : Fin 2) → δ i → ℂ)
    (Y : Fin 2 → Matrix O O ℂ) (U : Fin 2 → δ 0 × δ 1 → O → ℂ)
    (ha : ∀ i, (columns A i)ᴴ * columns A i = 1)
    (hp : ∀ i x, 0 ≤ p i x)
    (hx : ∀ i, (columns A i * diagonal (p i) * (columns A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (hc : ∀ e, ‖(Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩‖ ≤ ‖star (U 0 e) ⬝ᵥ U 1 e‖)
    (hb : ∀ i (x : δ i), (∑ e, if x = jdRepairEnd δ i e then
      star (U i e) ⬝ᵥ U i e else 0) ≤ 1)
    (hz : ∀ i, (∑ e, p i (jdRepairEnd δ i e) • vecProj (U i e)) ≤ Y i) :
    Exact (fun i => columns A i * diagonal (p i) * (columns A i)ᴴ) Y := by
  choose V hv hb' hz' using fun e => jdRepair_shrink (U 0 e) (U 1 e) (hc e)
  let W := ![U 0,V]
  refine jdRepair_columns A p Y W ha hx hy hv ?_ ?_
  · intro i x
    refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) (hb i x)
    split
    · fin_cases i
      · exact le_rfl
      · exact hb' e
    · exact le_rfl
  · intro i
    refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) (hz i)
    fin_cases i
    · exact le_rfl
    · exact hz' e _ (hp _ _)

end QuantumCommon
