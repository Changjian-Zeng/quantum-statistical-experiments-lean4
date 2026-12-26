import QuantumCommon.BinChannelPost
import QuantumCommon.BinInterpolation

/-! A fixed finite environment for the exact compression criterion. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {H G W E : Type} [Fintype H] [Fintype G] [Fintype W] [Fintype E]
  [DecidableEq H] [DecidableEq G] [DecidableEq W] [DecidableEq E]
  {A : Sq H} {B : Sq G} {J : Matrix H W ℂ}

theorem binChannel_dilate_kraus (T : CPTPMap H G) :
    ∃ K : Matrix (G × Fin T.krausLen) H ℂ, Kᴴ * K = 1 ∧
      ∀ X, (binChannel_drop G (Fin T.krausLen)).apply (K * X * Kᴴ) = T.apply X := by
  let K : Matrix (G × Fin T.krausLen) H ℂ :=
    Matrix.of fun p i => T.kraus p.2 p.1 i
  refine ⟨K, ?_, fun X => ?_⟩
  · ext i j
    have he := congrArg (fun M : Sq H => M i j) T.trace_preserving
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at he
    simp only [K, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact he
  · ext i j
    rw [binChannel_drop_apply]
    simp only [K, CPTPMap.apply, CPMap.apply, Matrix.sum_apply,
      Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]

theorem binChannel_dilate (T : CPTPMap H G) :
    ∃ K : Matrix (G × Fin (Fintype.card (H × G))) H ℂ, Kᴴ * K = 1 ∧
      ∀ X, (binChannel_drop G (Fin (Fintype.card (H × G)))).apply (K * X * Kᴴ) = T.apply X := by
  obtain ⟨U, hu, he⟩ := kraus_of_choi_psd T.toLinearMap T.apply_trace
    (channel_choi_psd _ (kraus_channel T))
  rw [← hu]
  obtain ⟨K, hk, hd⟩ := binChannel_dilate_kraus U
  exact ⟨K, hk, fun X => (hd X).trans (he X)⟩

lemma binChannel_isometry_contract {K : Matrix G H ℂ} (hk : Kᴴ * K = 1) :
    (1 - K * Kᴴ).PosSemidef := by
  have h := binChannel_contract (K := Kᴴ) (by
    rw [conjTranspose_conjTranspose, hk, sub_self]
    exact PosSemidef.zero)
  rwa [conjTranspose_conjTranspose] at h

/-- Any finite dilation of the anchor may be used for sufficiency. -/
theorem binChannel_marginal (hA : IsQuantumState A) (hB : IsQuantumState B)
    {c : ℝ} (hc : 1 ≤ c) (hJ : Jᴴ * J = 1)
    {V : Matrix (G × E) W ℂ} (hV : Vᴴ * V = 1)
    {Y : Sq (G × E)} (hY : Y.PosSemidef)
    (htr : ((c:ℂ) • B - (binChannel_drop G E).apply Y).PosSemidef)
    (h : ∀ t : ℝ, 0 < t → (Jᴴ * (A + t • (1 : Sq H))⁻¹ * J -
      Vᴴ * (Y + t • (1 : Sq (G × E)))⁻¹ * V).PosSemidef) :
    ∃ T : CPTPMap H G, (∀ X : Sq W, T.apply (J * X * Jᴴ) =
      (CPTPMap.ofIsometry V hV).apply X) ∧
      LoewnerLE (T.apply A) ((c:ℂ) • B) := by
  obtain ⟨K, hk, hK, hd⟩ := (binInterpolation hA.1 hY hJ).mp h
  have hm := (binChannel_drop G E).apply_posSemidef hd
  rw [CPTPMap.apply_sub] at hm
  have he := htr.add hm
  rw [sub_add_sub_cancel] at he
  obtain ⟨T, ht, hq⟩ := binChannel_post (binChannel_drop G E) hA hB hc
    (hJ.trans hV.symm) hk hK he
  exact ⟨T, fun X => (ht X).trans (binChannel_drop_iso hV X), hq⟩

/-- The same finite environment works for the anchor and the comparison
    operator. Its dimension is fixed independently of the selected channel. -/
theorem binChannel_marginal_iff (hA : IsQuantumState A) (hB : IsQuantumState B)
    {c : ℝ} (hc : 1 ≤ c) (hJ : Jᴴ * J = 1) (U : CPTPMap W G) :
    (∃ T : CPTPMap H G, (∀ X : Sq W, T.apply (J * X * Jᴴ) = U.apply X) ∧
      LoewnerLE (T.apply A) ((c:ℂ) • B)) ↔
    let F := Fin (Fintype.card (H × G))
    ∃ (V : Matrix (G × F) W ℂ) (hV : Vᴴ * V = 1) (Y : Sq (G × F)),
      (∀ X, (CPTPMap.ofIsometry V hV).apply X = U.apply X) ∧ Y.PosSemidef ∧
      ((c:ℂ) • B - (binChannel_drop G F).apply Y).PosSemidef ∧
      ∀ t : ℝ, 0 < t → (Jᴴ * (A + t • (1 : Sq H))⁻¹ * J -
        Vᴴ * (Y + t • (1 : Sq (G × F)))⁻¹ * V).PosSemidef := by
  dsimp only
  constructor
  · rintro ⟨T, ht, hd⟩
    obtain ⟨K, hk, he⟩ := binChannel_dilate T
    have hv : (K * J)ᴴ * (K * J) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hk,
        Matrix.one_mul, hJ]
    have hy := hA.1.mul_mul_conjTranspose_same K
    refine ⟨K * J, hv, K * A * Kᴴ, fun X => ?_, hy, ?_, ?_⟩
    · rw [← binChannel_drop_iso hv, ← ht, ← he]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    · rw [he]
      exact hd
    · exact (binInterpolation hA.1 hy hJ).mpr
        ⟨K, rfl, binChannel_isometry_contract hk, by rw [sub_self]; exact PosSemidef.zero⟩
  · rintro ⟨V, hv, Y, he, hy, ht, h⟩
    obtain ⟨T, hT, hd⟩ := binChannel_marginal hA hB hc hJ hv hy ht h
    exact ⟨T, fun X => (hT X).trans (he X), hd⟩

end QuantumCommon
