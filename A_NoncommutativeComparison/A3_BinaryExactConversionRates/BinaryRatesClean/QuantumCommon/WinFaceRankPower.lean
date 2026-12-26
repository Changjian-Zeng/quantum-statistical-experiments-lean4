import QuantumCommon.WinFaceRank

/-! Exact minimum for a pure input anchor and a faithful output anchor
    on the original tensor powers, independently of the weak rows. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1300000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m : ℕ} {c : ℝ}

omit [DecidableEq I] in
theorem winFace_anchor_card (u : WinFace X) (hz : (X 1).IsHermitian) :
    Fintype.card u.W = (X 1).rank := by
  rw [index_support_rank u.corePos u.anchor]
  have he := index_support_embed (X := fun _ : Unit => X 1) (fun _ => hz)
    (fun _ => u.fixed 1) ()
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc
      (X 1).rank = (u.U * (u.Uᴴ * X 1 * u.U) * u.Uᴴ).rank := congrArg Matrix.rank he.symm
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [DecidableEq I] in
theorem winFace_anchor_pure (u : WinFace (fun i => tensorPowerMat (X i) n))
    {z : I → ℂ} (hz : X 1 = vecProj z) : Fintype.card u.W = 1 := by
  have he : tensorPowerMat (X 1) n = vecProj (wordVec z n) := by rw [hz,binStart_word]
  have hh : (tensorPowerMat (X 1) n).IsHermitian := he.symm ▸ vecProj_isHermitian _
  have h := winFace_anchor_card u hh
  rw [he] at h
  have hp : 0 < Fintype.card u.W := Fintype.card_pos
  let A : Matrix (Fin n → I) Unit ℂ := Matrix.of fun i _ => wordVec z n i
  have ha : vecProj (wordVec z n) = A * Aᴴ := by
    ext i j : 1
    simp [Matrix.mul_apply, vecProj_apply, A]
  rw [ha] at h
  have hu : (A * Aᴴ).rank ≤ 1 :=
    (rank_mul_le_left _ _).trans (by simpa only [Fintype.card_unit] using rank_le_card_width A)
  omega

theorem winFace_anchor_full (v : WinFace (fun i => tensorPowerMat (Y i) m))
    (hy : (Y 1).PosDef) : Fintype.card v.W = (Fintype.card G)^m := by
  have h := tensorPowerMat_posDef hy m
  rw [winFace_anchor_card v h.1, Matrix.rank_of_isUnit _ h.isUnit,
    Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq I] in
theorem winFace_rank_power (u : WinFace (fun i => tensorPowerMat (X i) n))
    (v : WinFace (fun i => tensorPowerMat (Y i) m)) (Ψ : CPTPMap u.W v.W)
    {z : I → ℂ} (hz : X 1 = vecProj z) (hy : (Y 1).PosDef)
    (h : Ψ.apply u.core = v.core) :
    winKrausCount Ψ = (Fintype.card G)^m :=
  (winFace_rank_one u v Ψ h (winFace_anchor_pure u hz)).trans (winFace_anchor_full v hy)

theorem winFace_rank_qubit {Z : Fin 2 → Sq (Fin 2)}
    (u : WinFace (fun i => tensorPowerMat (X i) n))
    (v : WinFace (fun i => tensorPowerMat (Z i) m)) (Ψ : CPTPMap u.W v.W)
    {z : I → ℂ} (hz : X 1 = vecProj z) (hy : (Z 1).PosDef)
    (h : WinMeets u v Ψ c) : winKrausCount Ψ = 2^m := by
  simpa only [Fintype.card_fin] using winFace_rank_power u v Ψ hz hy h.1

end QuantumCommon
