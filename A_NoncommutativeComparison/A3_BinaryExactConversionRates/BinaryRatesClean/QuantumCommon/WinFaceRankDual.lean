import QuantumCommon.WinKrausRank
import QuantumCommon.WinFaceRank

/-! Trace preservation alone bounds the input dimension. Applying the
anchor equation in the other direction gives a two-sided size bound. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
set_option maxHeartbeats 1300000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem winFace_rank_dual (Ψ : CPTPMap I G) :
    Fintype.card I ≤ winKrausCount Ψ * Fintype.card G := by
  obtain ⟨Φ,hΦ,_⟩ := (winKrausCount_least Ψ).1
  have ht : (winPsiStack Φ.kraus)ᴴ * winPsiStack Φ.kraus = 1 := by
    rw [winPsiStack_gram]
    exact Φ.trace_preserving
  have h := (rank_mul_le_right (winPsiStack Φ.kraus)ᴴ (winPsiStack Φ.kraus)).trans
    (rank_le_card_height _)
  rwa [ht,rank_one,Fintype.card_prod,Fintype.card_fin,hΦ,mul_comm] at h

theorem winFace_choi_dual (Ψ : CPTPMap I G) :
    Fintype.card I ≤ (choiOnPairs Ψ.toLinearMap).rank * Fintype.card G := by
  rw [← winKraus_rank]
  exact winFace_rank_dual Ψ

theorem winFace_choi_single (Ψ : CPTPMap I G) (hg : Fintype.card G = 1) :
    (choiOnPairs Ψ.toLinearMap).rank = Fintype.card I := by
  have hl := winFace_rank_dual Ψ
  have hu := (winKrausCount_le Ψ).trans (min_le_left _ _)
  rw [hg,mul_one] at hl
  rw [Fintype.card_prod,hg,mul_one] at hu
  rw [← winKraus_rank]
  exact le_antisymm hu hl

omit [DecidableEq I] [DecidableEq G] in
theorem winFace_choi_bounds {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W) (h : Ψ.apply u.core = v.core) :
    let k := (choiOnPairs Ψ.toLinearMap).rank
    Fintype.card u.W ≤ k * Fintype.card v.W ∧
    Fintype.card v.W ≤ k * Fintype.card u.W ∧
    k ≤ min (Fintype.card u.W * Fintype.card v.W) Ψ.krausLen := by
  dsimp only
  rw [← winKraus_rank,← Fintype.card_prod]
  exact ⟨winFace_rank_dual Ψ, winFace_rank_anchor u v Ψ h, winKrausCount_le Ψ⟩

end QuantumCommon
