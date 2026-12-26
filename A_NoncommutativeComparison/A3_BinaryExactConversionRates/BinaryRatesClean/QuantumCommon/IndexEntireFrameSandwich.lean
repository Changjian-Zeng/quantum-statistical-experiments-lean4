import QuantumCommon.IndexPathBounds
import QuantumCommon.IndexOrderTensor

/-! Bounds on path outputs for a common returned auxiliary. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {I J K τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {X : τ → Sq I} {Y : τ → Sq J} {D : τ → Sq K}
    {i : τ} {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J} {C : Sq K} {n m : ℕ}

theorem indexPath_aux_sandwich (hx : ∀ j, IsQuantumState (X j))
    (hy : ∀ j, IsQuantumState (Y j)) (hd : ∀ j, IsQuantumState (D j))
    (hc : C.PosSemidef) (hC : ∀ j, (D j - C).PosSemidef)
    (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (T : CPTPMap ((Fin n → I) × K) ((Fin m → J) × K))
    (ht : ∀ j, T.apply (tensorPowerMat (X j) n ⊗ₖ D j) = tensorPowerMat (Y j) m ⊗ₖ D j) :
    ((tensorPowerMat N m ⊗ₖ 1) - T.apply (tensorPowerMat M n ⊗ₖ C)).PosSemidef := by
  obtain ⟨P,hp⟩ := indexPath_exists (fun j => (hd j).1) i l
  have hP := indexPath_result_psd hp (hd i).1
  have hl := indexPath_lower hp hc hC
  have hu := psd_le_one_of_trace_re_le_one hP (indexPath_bounds hp hd).2
  have hx' := tensorPowerMat_posSemidef (indexPath_result_psd h (hx i).1) n
  have hy' := tensorPowerMat_posSemidef (indexPath_result_psd g (hy i).1) m
  have ha := indexOrder_kron_mono hx' hc
    (B := tensorPowerMat M n) (by rw [sub_self]; exact PosSemidef.zero) hl
  have hb := indexOrder_kron_mono hy' hP
    (B := tensorPowerMat N m) (by rw [sub_self]; exact PosSemidef.zero) hu
  have hf := indexPath_data (indexPath_tensor (indexPath_power h n) hp)
    (indexPath_tensor (indexPath_power g m) hp) T.toLinearMap
    (fun _ hv => T.apply_posSemidef hv) ht
  have he := T.apply_posSemidef ha
  change (T.toLinearMap _).PosSemidef at he
  rw [map_sub] at he
  have hs := (hb.add hf).add he
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at hs
  exact hs

end QuantumCommon
