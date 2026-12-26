import QuantumCommon.BinChannelDilation

/-! Faithful completion of the Stinespring output on the orthogonal complement. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {H D E : Type} [Fintype H] [Fintype D] [Fintype E]
  [DecidableEq H] [DecidableEq D] [DecidableEq E]
  {A : Sq H} {B : Sq D}

omit [Fintype H] [DecidableEq H] in
lemma binPadding_reduce {X : Sq H} (hx : X.PosSemidef) {a b : ℝ} (hle : a ≤ b)
    (h : (A - (b:ℂ) • X).PosSemidef) : (A - (a:ℂ) • X).PosSemidef := by
  have hs := hx.smul (show (0:ℂ) ≤ (b:ℂ) - (a:ℂ) by exact_mod_cast sub_nonneg.mpr hle)
  rw [sub_smul] at hs
  simpa only [sub_add_sub_cancel] using h.add hs

/-- Any positive excess over the requested scale absorbs the projection
    onto the unused part of the output space. -/
theorem binPadding_extend (hA : A.PosDef) (hB : B.PosDef)
    {V : Matrix (D × E) H ℂ} (hV : Vᴴ * V = 1)
    (ht : (binChannel_drop D E).apply (V * A * Vᴴ) = B)
    {d c : ℝ} (hd : 0 < d) (hc : d < c) :
    ∃ R : Sq (D × E), R.PosDef ∧ R * V = (d:ℂ) • (V * A) ∧
      ((c:ℂ) • B - (binChannel_drop D E).apply R).PosSemidef := by
  let P : Sq (D × E) := 1 - V * Vᴴ
  let U := binChannel_drop D E
  have hp : P.PosSemidef := binChannel_isometry_contract hV
  have hq := U.apply_posSemidef hp
  have hd' : (0:ℂ) < (d:ℂ) := by exact_mod_cast hd
  have hc' : (0:ℂ) < (c:ℂ) - (d:ℂ) := by exact_mod_cast sub_pos.mpr hc
  obtain ⟨a, ha, h₁⟩ := mean_psd_scale (hA.smul hd') PosSemidef.one
  obtain ⟨b, hb, h₂⟩ := mean_psd_scale (hB.smul hc') hq
  let t := min a b
  have ht' : (0:ℂ) < (t:ℂ) := by exact_mod_cast (show 0 < t from lt_min ha hb)
  have e₁ := binPadding_reduce PosSemidef.one (min_le_left a b) h₁
  have e₂ := binPadding_reduce hq (min_le_right a b) h₂
  let R := (d:ℂ) • (V * A * Vᴴ) + (t:ℂ) • P
  refine ⟨R, ?_, ?_, ?_⟩
  · have he := (PosDef.one.smul ht').add_posSemidef (e₁.mul_mul_conjTranspose_same V)
    convert he using 1
    unfold R P t
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, smul_sub]
    abel
  · have hz : P * V = 0 := by
      unfold P
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    unfold R
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hz, smul_zero, add_zero,
      Matrix.mul_assoc _ Vᴴ V, hV, Matrix.mul_one]
  · unfold R
    rw [CPTPMap.apply_add, CPTPMap.apply_smul, CPTPMap.apply_smul, ht, ← sub_sub,
      ← sub_smul]
    exact e₂

/-- The dimension bound comes from the Choi matrix of the original channel. -/
theorem binPadding_general (hA : A.PosDef) (hB : B.PosDef)
    (T : CPTPMap H D) (ht : T.apply A = B) {d c : ℝ} (hd : 0 < d) (hc : d < c) :
    ∃ (V : Matrix (D × Fin (Fintype.card (H × D))) H ℂ) (hV : Vᴴ * V = 1)
      (R : Sq (D × Fin (Fintype.card (H × D)))),
      (∀ X, (CPTPMap.ofIsometry V hV).apply X = T.apply X) ∧ R.PosDef ∧
      R * V = (d:ℂ) • (V * A) ∧
      ((c:ℂ) • B - (binChannel_drop D _).apply R).PosSemidef := by
  obtain ⟨V, hv, he⟩ := binChannel_dilate T
  obtain ⟨R, hr⟩ := binPadding_extend hA hB hv ((he A).trans ht) hd hc
  exact ⟨V, hv, R, fun X => (binChannel_drop_iso hv X).symm.trans (he X), hr⟩

theorem binPadding (hA : A.PosDef) (hB : B.PosDef)
    (T : CPTPMap H D) (ht : T.apply A = B) {c : ℝ} (hc : 4 < c) :
    ∃ (V : Matrix (D × Fin (Fintype.card (H × D))) H ℂ) (hV : Vᴴ * V = 1)
      (R : Sq (D × Fin (Fintype.card (H × D)))),
      (∀ X, (CPTPMap.ofIsometry V hV).apply X = T.apply X) ∧ R.PosDef ∧
      R * V = (4:ℂ) • (V * A) ∧
      ((c:ℂ) • B - (binChannel_drop D _).apply R).PosSemidef := by
  simpa only [Complex.ofReal_ofNat] using
    binPadding_general hA hB T ht (by norm_num : (0:ℝ) < 4) hc

end QuantumCommon
