import QuantumCommon.CyclicUpper
import QuantumCommon.CyclicLower
import QuantumCommon.CyclicEmbed
import QuantumCommon.OrbitFreqPure
import QuantumCommon.WeightGeneral

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype τ] [DecidableEq τ] [Nonempty τ] {k : ℕ}

/-- Exact dimension for one faithful row and one nonzero pure row. -/
theorem cyclic_memory_iff {P : Matrix ι ι ℂ} {u : ι → ℂ} (hp : P.PosDef)
    (hu : u ≠ 0) :
    ViaMemory k ![P,vecProj u] ![P,vecProj u] ↔
      Module.finrank ℂ (cyclicSpace P u) ≤ k := by
  rw [memory_rank_iff]
  exact ⟨cyclic_rank_lower hp hu, cyclic_rank_upper hp.isHermitian hu⟩

theorem cyclic_power_memory_iff {P : Matrix ι ι ℂ} {u : ι → ℂ} (hp : P.PosDef)
    (hu : u ≠ 0) (n : ℕ) :
    ViaMemory k (fun i => tensorPowerMat (![P,vecProj u] i) n)
      (fun i => tensorPowerMat (![P,vecProj u] i) n) ↔
      Module.finrank ℂ (cyclicSpace (tensorPowerMat P n) (wordVec u n)) ≤ k := by
  have he : (fun i => tensorPowerMat (![P,vecProj u] i) n) =
      ![tensorPowerMat P n, vecProj (wordVec u n)] := by
    funext i
    fin_cases i
    · rfl
    · exact pure_tensor_row u n
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hu
  have hw : wordVec u n ≠ 0 := fun h =>
    (show u a ^ n ≠ 0 from pow_ne_zero n ha) (by simpa [wordVec] using congrFun h (fun _ => a))
  rw [he]
  exact cyclic_memory_iff (tensorPowerMat_posDef hp n) hw

theorem embedded_power_bound (X : Fin 2 → Matrix ι ι ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1)
    (hne : X 0 * X 1 ≠ X 1 * X 0) (V : Matrix τ ι ℂ) (hv : Vᴴ * V = 1)
    {n d : ℕ} (D : QuantumCat.Experiment 2 d) (hd : QuantumCat.IsPairwiseNonOrthogonal D)
    (h : ViaMemory k (fun i => tensorPowerMat (V * X i * Vᴴ) n ⊗ₖ D i)
      (fun i => tensorPowerMat (V * X i * Vᴴ) n ⊗ₖ D i)) : n + 1 ≤ k := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd.1⟩⟩
  exact noncommuting_catalyst_rank X hp ht hne D hd
    ((rankExact_isometry_power_aux_iff X D V hv n).mp ((memory_rank_iff _ _ _).mp h))

end QuantumCommon
