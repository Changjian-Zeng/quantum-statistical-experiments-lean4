import QuantumCommon.AltStep
import QuantumCommon.AltHellyGrid

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


variable {u : WinFace X} {v : WinFace Y} {N : ℕ} {r L : ℝ} {C : Sq (u.W × v.W)}

def altLoss (L : ℝ) (N : ℕ) : ℝ := L^2 * Real.exp L * (N:ℝ)⁻¹

theorem altPath_rat (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hc : 0 < c) (hC : C ∈ altDomain u v) {q : ℚ} (hq : (q:ℝ) ≠ 0) :
    altPath u v c q C = altMatrix u v c q C := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  rw [altPath_eq hx hy u v hc hq,altMatrix]
  rw [winDual_eq]

theorem altGrid_restrict (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hc : 0 < c) (hN : 2 ≤ N) (h : AltLevel u v c r C) :
    AltGridShift u v c (winNetNat N) r C := by
  refine ⟨h.1,fun q hq => ?_⟩
  obtain ⟨hl,hu,hn⟩ := winNetNat_good hN q hq
  rw [← altPath_rat hx hy hc h.1 hn]
  exact h.2 ⟨q,hl.le,hu.le⟩

/-- The two spectral families move in the same direction, so only one
    of the two one-sided errors enters the estimate. -/
theorem altGrid_extend (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hc : 0 < c) (hw : WinFits u v c L) (hN : 2 ≤ N)
    (h : AltGridShift u v c (winNetNat N) r C) :
    AltLevel u v c (r - altLoss L N) C := by
  refine ⟨h.1,fun s => ?_⟩
  obtain ⟨q,hq,hδ⟩ := winNetNat_close hN s s.property
  obtain ⟨hl,hu,hn⟩ := winNetNat_good hN q hq
  have hq' : (q:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨hl.le,hu.le⟩
  have hp := h.2 q hq
  rw [← altPath_rat hx hy hc h.1 hn] at hp
  have hu' (i) := inv_pos.mpr (u.weakPos.eigenvalues_pos i)
  have hv' (j) := mul_pos (inv_pos.mpr hc) (inv_pos.mpr (v.weakPos.eigenvalues_pos j))
  have he : L^2 * Real.exp L * |s.val - (q:ℝ)| ≤ altLoss L N :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  rcases le_total (q:ℝ) s.val with hqs|hsq
  · refine altPath_step (a := 0) (b := -altLoss L N) u v h.1 hp (by linarith) ?_ ?_
    · intro i
      rw [zero_add]
      exact winSlope_mono (hu' i) hqs
    · intro j
      have hk := winSlope_lip (hv' j) (hw.2 j) hq' s.property
      rw [abs_sub_comm] at hk
      linarith only [hk,he]
  · refine altPath_step (a := -altLoss L N) (b := 0) u v h.1 hp (by linarith) ?_ ?_
    · intro i
      linarith only [winSlope_lip (hu' i) (hw.1 i) s.property hq',he]
    · intro j
      rw [zero_add]
      exact winSlope_mono (hv' j) hsq

theorem altGrid_error (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hc : 0 < c) (hw : WinFits u v c L) (hN : 2 ≤ N)
    (hr : AltBest u v c r) {g : ℝ}
    (hg : ∀ t, (∃ C, AltGridShift u v c (winNetNat N) t C) ↔ t ≤ g) :
    r ≤ g ∧ g ≤ r + altLoss L N := by
  obtain ⟨A,hA⟩ := (hr r).mpr le_rfl
  obtain ⟨B,hB⟩ := (hg g).mpr le_rfl
  exact ⟨(hg r).mp ⟨A,altGrid_restrict hx hy hc hN hA⟩,sub_le_iff_le_add.mp
    ((hr _).mp ⟨B,altGrid_extend hx hy hc hw hN hB⟩)⟩

theorem altGrid_negative (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hc : 0 < c) (hw : WinFits u v c L) (hN : 2 ≤ N)
    (hr : AltBest u v c r) (he : r + altLoss L N < 0) :
    AltFails u v c (winNetNat N) := by
  apply (altFails_iff hx hy _ _ _ _).mpr
  intro C hC
  have h := (hr _).mp ⟨C,altGrid_extend hx hy hc hw hN ((altGridShift_zero _ _ _ _ _).mpr hC)⟩
  linarith

end QuantumCommon
