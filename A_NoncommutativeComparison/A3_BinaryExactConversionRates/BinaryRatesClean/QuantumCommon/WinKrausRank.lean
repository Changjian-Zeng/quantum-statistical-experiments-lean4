import QuantumCommon.WinKrausCount
import QuantumCommon.IndexEntireFrameSupport

/-! The minimum is the rank of the Choi matrix in the project's input-first
index order. The zero-rank case is included. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
private theorem winKraus_unit (K : Matrix W I ℂ) (a b : I) (i j : W) :
    (K * Matrix.single a b (1 : ℂ) * Kᴴ) i j = K i a * star (K j b) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul]

private theorem winKraus_normalize (Φ : CPMap I W)
    (ht : ∀ A, (Φ.apply A).trace = A.trace) : Φ.krausSum = 1 := by
  have h (A : Sq I) (a b : I) : (A * Matrix.single b a (1:ℂ)).trace = A a b := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite]
  ext a b : 1
  rw [← h Φ.krausSum a b, ← h (1 : Sq I) a b, ← Φ.apply_trace, ht, Matrix.one_mul]

theorem winKraus_factor (Ψ : CPTPMap I W) {E : Type} [Fintype E]
    (V : Matrix (I × W) E ℂ) (hv : V * Vᴴ = choiOnPairs Ψ.toLinearMap) :
    WinKrausSize Ψ (Fintype.card E) := by
  let e := Fintype.equivFin E
  let K : Fin (Fintype.card E) → Matrix W I ℂ :=
    fun r => Matrix.of fun j i => V (i,j) (e.symm r)
  let Φ : CPMap I W := ⟨Fintype.card E,K⟩
  have hu (a b : I) : Φ.toLinearMap (Matrix.single a b 1) =
      Ψ.toLinearMap (Matrix.single a b 1) := by
    ext i j : 1
    change (∑ r, K r * Matrix.single a b (1:ℂ) * (K r)ᴴ) i j =
      (choiOnPairs Ψ.toLinearMap) (a,i) (b,j)
    rw [Matrix.sum_apply, ← e.sum_comp, ← hv, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by
      rw [winKraus_unit]
      simp only [K, of_apply, Equiv.symm_apply_apply, Matrix.conjTranspose_apply]
  have happly (Z : Sq I) : Φ.toLinearMap Z = Ψ.toLinearMap Z := by
    have hZ : (∑ a, ∑ b, (Z a b) • Matrix.single a b (1:ℂ)) = Z := by
      ext i j : 1
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [← hZ]
    simp only [map_sum, map_smul, hu]
  have hnorm : Φ.krausSum = 1 := winKraus_normalize Φ (fun Z =>
    (congrArg Matrix.trace (happly Z)).trans (Ψ.apply_trace Z))
  exact ⟨⟨Φ,hnorm⟩,rfl,happly⟩

theorem winKraus_rank_le (Ψ : CPTPMap I W) :
    (choiOnPairs Ψ.toLinearMap).rank ≤ Ψ.krausLen := by
  let V : Matrix (I × W) (Fin Ψ.krausLen) ℂ := Matrix.of fun p k => Ψ.kraus k p.2 p.1
  have hv : choiOnPairs Ψ.toLinearMap = V * Vᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 1
    change (∑ k, Ψ.kraus k * Matrix.single a b (1:ℂ) * (Ψ.kraus k)ᴴ) i j = _
    rw [Matrix.sum_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => winKraus_unit _ _ _ _ _
  rw [hv]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width V)

theorem winKraus_rank_size (Ψ : CPTPMap I W) :
    WinKrausSize Ψ (choiOnPairs Ψ.toLinearMap).rank := by
  let M := choiOnPairs Ψ.toLinearMap
  have hm : M.PosSemidef := channel_choi_psd _ (kraus_channel Ψ)
  by_cases h : M = 0
  · have hv : (0 : Matrix (I × W) (Fin 0) ℂ) * (0 : Matrix (I × W) (Fin 0) ℂ)ᴴ = M := by
      rw [Matrix.zero_mul,h]
    have he := winKraus_factor Ψ _ hv
    change WinKrausSize Ψ M.rank
    simpa only [h, rank_zero,Fintype.card_fin] using he
  obtain ⟨E,f,d,_,U,_,he,hp⟩ := frame_support_single hm h
  let R := CFC.sqrt (Uᴴ * M * U)
  have hr : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : R * R = Uᴴ * M * U := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have hv : U * R * (U * R)ᴴ = M := by
    rw [conjTranspose_mul,hr.eq, ← Matrix.mul_assoc, Matrix.mul_assoc U R R,hs]
    exact index_support_embed (X := fun _ : Unit => M) (fun _ => hm.1) (fun _ => he) ()
  exact (index_support_rank hp he) ▸ winKraus_factor Ψ _ hv

theorem winKraus_rank (Ψ : CPTPMap I W) :
    winKrausCount Ψ = (choiOnPairs Ψ.toLinearMap).rank := by
  apply le_antisymm ((winKrausCount_least Ψ).2 (winKraus_rank_size Ψ))
  obtain ⟨Φ,hΦ,he⟩ := (winKrausCount_least Ψ).1
  have h : Φ.toLinearMap = Ψ.toLinearMap := LinearMap.ext he
  rw [← h,← hΦ]
  exact winKraus_rank_le Φ

end QuantumCommon
