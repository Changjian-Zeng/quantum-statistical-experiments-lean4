import QuantumCommon.WinFaceTest
import QuantumCommon.WinKrausCount
import QuantumCommon.IndexEntireFrameSupport

/-! The anchor equation forces a lower bound on every equivalent Kraus family. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {c : ℝ}

theorem winFace_apply_rank (Ψ : CPTPMap I G) (Z : Sq I) :
    (Ψ.apply Z).rank ≤ winKrausCount Ψ * Fintype.card I := by
  obtain ⟨Φ,hk,he⟩ := (winKrausCount_least Ψ).1
  let U : Matrix G (Fin Φ.krausLen × I) ℂ :=
    Matrix.of fun i r => (Φ.kraus r.1 * Z) i r.2
  let V : Matrix (Fin Φ.krausLen × I) G ℂ :=
    Matrix.of fun r j => (Φ.kraus r.1)ᴴ r.2 j
  have h : Φ.apply Z = U * V := by
    ext i j : 1
    simp only [CPTPMap.apply, CPMap.apply, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, U, V, of_apply]
  rw [← he Z, h]
  exact (rank_mul_le_left _ _).trans
    (by simpa only [Fintype.card_prod, Fintype.card_fin, hk] using rank_le_card_width U)

omit [DecidableEq I] [DecidableEq G] in
theorem winFace_rank_anchor (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W)
    (h : Ψ.apply u.core = v.core) :
    Fintype.card v.W ≤ winKrausCount Ψ * Fintype.card u.W := by
  have hs := winFace_apply_rank Ψ u.core
  rw [h, WinFace.core, Matrix.rank_of_isUnit _ v.corePos.isUnit] at hs
  exact hs

theorem winFace_rank (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W)
    (h : WinMeets u v Ψ c) :
    Fintype.card v.W ≤ winKrausCount Ψ * Fintype.card u.W :=
  winFace_rank_anchor u v Ψ h.1

omit [DecidableEq I] [DecidableEq G] in
theorem winFace_rank_one (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W)
    (h : Ψ.apply u.core = v.core) (hu : Fintype.card u.W = 1) :
    winKrausCount Ψ = Fintype.card v.W := by
  have h₁ := winFace_rank_anchor u v Ψ h
  have h₂ := (winKrausCount_le Ψ).trans (min_le_left _ _)
  rw [hu,mul_one] at h₁
  rw [Fintype.card_prod,hu,one_mul] at h₂
  exact le_antisymm h₂ h₁

theorem winFace_exponential (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W)
    (h : WinMeets u v Ψ c) (hu : Fintype.card u.W = 1)
    {n : ℕ} (hv : Fintype.card v.W = 2^n) : winKrausCount Ψ = 2^n :=
  (winFace_rank_one u v Ψ h.1 hu).trans hv

end QuantumCommon
