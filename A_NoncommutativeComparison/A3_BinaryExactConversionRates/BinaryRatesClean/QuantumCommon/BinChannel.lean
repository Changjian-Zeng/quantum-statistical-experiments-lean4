import QuantumCommon.BinRow

/-! Completing a contraction by a single replacement branch. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1000000

variable {H G W : Type} [Fintype H] [Fintype G] [Fintype W]
  [DecidableEq H] [DecidableEq G] [DecidableEq W]
  {A : Matrix H H ℂ} {B : Matrix G G ℂ}
  {J : Matrix H W ℂ} {V : Matrix G W ℂ}
  {K : Matrix G H ℂ}

omit [DecidableEq G] in
/-- A zero residual may use any fallback state. -/
lemma binChannel_normalize (hB : IsQuantumState B)
    {D : Matrix G G ℂ} (hd : D.PosSemidef) :
    ∃ R : Matrix G G ℂ, IsQuantumState R ∧ D.trace • R = D := by
  by_cases h : D.trace = 0
  · exact ⟨B, hB, by rw [hd.trace_eq_zero_iff.mp h, trace_zero, zero_smul]⟩
  have hn : (0:ℂ) ≤ D.trace⁻¹ := by
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hd.trace_nonneg
    have he : (D.trace.re:ℂ) = D.trace := Complex.ext rfl hi
    rw [← he]
    exact_mod_cast inv_nonneg.mpr hr
  refine ⟨D.trace⁻¹ • D, ⟨hd.smul hn, ?_⟩, ?_⟩
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ h]
  · rw [smul_inv_smul₀ h]

/-- The output-side contraction inequality is sufficient. -/
lemma binChannel_contract (hK : (1 - K * Kᴴ).PosSemidef) :
    (1 - Kᴴ * K).PosSemidef := by
  have h := binRow_reverse (A := (1 : Matrix H H ℂ)) (B := (1 : Matrix G G ℂ))
    (K := K) PosDef.one PosDef.one (by simpa only [Matrix.mul_one] using hK)
  simpa using h

/-- All missing trace is sent to one fixed state. This formula holds on
    the full matrix algebra, including nondiagonal matrix units. -/
theorem binChannel_fill (hK : (1 - K * Kᴴ).PosSemidef)
    {R : Matrix G G ℂ} (hr : IsQuantumState R) :
    ∃ T : CPTPMap H G, ∀ X, T.apply X =
      K * X * Kᴴ + (X.trace - (K * X * Kᴴ).trace) • R := by
  obtain ⟨U, hu⟩ := constant_state_channel H R hr
  obtain ⟨D, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (binChannel_contract hK).nonneg
  rw [Matrix.star_eq_conjTranspose] at hd
  let P : CPMap H G := ⟨1, fun _ => K⟩
  let Q : CPMap H G := ⟨U.krausLen, fun i => U.kraus i * D⟩
  have hq : Q.krausSum = Dᴴ * D := by
    calc
      _ = Dᴴ * (∑ i, (U.kraus i)ᴴ * U.kraus i) * D := by
        simp only [Q, CPMap.krausSum, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_assoc]
      _ = _ := by rw [U.trace_preserving, Matrix.mul_one]
  have ht : P.krausSum + Q.krausSum = 1 := by
    rw [hq, ← hd]
    simp [P, CPMap.krausSum]
  obtain ⟨T, hT⟩ := merge_cp_branches P Q ht
  refine ⟨T, fun X => ?_⟩
  have hp : P.apply X = K * X * Kᴴ := by simp [P, CPMap.apply]
  have he : Q.apply X = U.apply (D * X * Dᴴ) := by
    simp only [Q, CPMap.apply, CPTPMap.apply, conjTranspose_mul, Matrix.mul_assoc]
  have hm : (D * X * Dᴴ).trace = X.trace - (K * X * Kᴴ).trace := by
    rw [trace_mul_cycle, ← hd, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      trace_mul_cycle K X Kᴴ]
  rw [hT, hp, he, hu, hm]

omit [DecidableEq W] [DecidableEq H] [DecidableEq G] in
lemma binChannel_intersection (hk : K * J = V) (hgram : Jᴴ * J = Vᴴ * V)
    (X : Matrix W W ℂ) :
    K * (J * X * Jᴴ) * Kᴴ = V * X * Vᴴ ∧
      (J * X * Jᴴ).trace = (V * X * Vᴴ).trace := by
  constructor
  · rw [← hk]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  · rw [trace_mul_cycle, trace_mul_cycle V X Vᴴ, hgram]

omit [DecidableEq W] in
/-- Equal Gram matrices suffice for exact action on the whole prescribed
    subspace. The signed difference is an explicit multiple of a state. -/
theorem binChannel_residual (hA : IsQuantumState A) (hB : IsQuantumState B)
    {c : ℝ} (hgram : Jᴴ * J = Vᴴ * V) (hk : K * J = V)
    (hK : (1 - K * Kᴴ).PosSemidef)
    (hdom : ((c:ℂ) • B - K * A * Kᴴ).PosSemidef) :
    ∃ (T : CPTPMap H G) (R : Matrix G G ℂ), IsQuantumState R ∧
      (∀ X : Matrix W W ℂ, T.apply (J * X * Jᴴ) = V * X * Vᴴ) ∧
      (c:ℂ) • B - T.apply A = ((c:ℂ) - 1) • R := by
  obtain ⟨R, hr, he⟩ := binChannel_normalize hB hdom
  obtain ⟨T, ht⟩ := binChannel_fill hK hr
  refine ⟨T, R, hr, fun X => ?_, ?_⟩
  · obtain ⟨hm, htr⟩ := binChannel_intersection hk hgram X
    rw [ht, hm, htr, sub_self, zero_smul, add_zero]
  · rw [trace_sub, trace_smul, smul_eq_mul, hB.2, mul_one] at he
    rw [ht, hA.2, ← sub_sub, ← he, ← sub_smul]
    congr 1
    ring

/-- Trace-preserving completion with exact action on every prescribed
    matrix unit and domination of the normalized second output. -/
theorem binChannel_complete (hA : IsQuantumState A) (hB : IsQuantumState B)
    {c : ℝ} (hc : 1 ≤ c) (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1)
    (hk : K * J = V) (hK : (1 - K * Kᴴ).PosSemidef)
    (hdom : ((c:ℂ) • B - K * A * Kᴴ).PosSemidef) :
    ∃ T : CPTPMap H G, (∀ X : Matrix W W ℂ, T.apply (J * X * Jᴴ) = V * X * Vᴴ) ∧
      LoewnerLE (T.apply A) ((c:ℂ) • B) := by
  obtain ⟨T, R, hr, ht, he⟩ := binChannel_residual hA hB (hJ.trans hV.symm) hk hK hdom
  refine ⟨T, ht, ?_⟩
  unfold LoewnerLE
  rw [he]
  exact hr.1.smul (show (0:ℂ) ≤ (c:ℂ) - 1 by exact_mod_cast sub_nonneg.mpr hc)

end QuantumCommon
