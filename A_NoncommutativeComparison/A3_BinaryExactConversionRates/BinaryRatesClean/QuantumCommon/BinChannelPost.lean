import QuantumCommon.BinChannel

/-! A contraction followed by arbitrary quantum processing. The deficit
    is measured before the processing and repaired on its output. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1000000

variable {H G W D : Type} [Fintype H] [Fintype G] [Fintype W] [Fintype D]
  [DecidableEq H] [DecidableEq G] [DecidableEq W] [DecidableEq D]
  {A : Matrix H H ℂ} {B : Matrix G G ℂ}
  {J : Matrix H W ℂ} {V : Matrix D W ℂ}
  {K : Matrix D H ℂ}

/-- Precomposition of a channel with one Kraus operator. -/
def binChannel_branch (U : CPTPMap D G) (K : Matrix D H ℂ) : CPMap H G :=
  ⟨U.krausLen, fun i => U.kraus i * K⟩

lemma binChannel_branch_sum (U : CPTPMap D G) (K : Matrix D H ℂ) :
    (binChannel_branch U K).krausSum = Kᴴ * K := by
  calc
    _ = Kᴴ * (∑ i, (U.kraus i)ᴴ * U.kraus i) * K := by
      simp only [binChannel_branch, CPMap.krausSum, conjTranspose_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rfl
    _ = _ := by rw [U.trace_preserving, Matrix.mul_one]

lemma binChannel_branch_apply (U : CPTPMap D G) (K : Matrix D H ℂ) (X : Sq H) :
    (binChannel_branch U K).apply X = U.apply (K * X * Kᴴ) := by
  simp only [binChannel_branch, CPMap.apply, CPTPMap.apply, conjTranspose_mul, Matrix.mul_assoc]
  rfl

theorem binChannel_post_fill (U : CPTPMap D G) (hK : (1 - K * Kᴴ).PosSemidef)
    {R : Matrix G G ℂ} (hr : IsQuantumState R) :
    ∃ T : CPTPMap H G, ∀ X, T.apply X =
      U.apply (K * X * Kᴴ) + (X.trace - (K * X * Kᴴ).trace) • R := by
  obtain ⟨L, hl⟩ := constant_state_channel H R hr
  obtain ⟨F, hf⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (binChannel_contract hK).nonneg
  rw [Matrix.star_eq_conjTranspose] at hf
  have ht : (binChannel_branch U K).krausSum + (binChannel_branch L F).krausSum = 1 := by
    rw [binChannel_branch_sum, binChannel_branch_sum, ← hf, add_sub_cancel]
  obtain ⟨T, hT⟩ := merge_cp_branches _ _ ht
  refine ⟨T, fun X => ?_⟩
  have hm : (F * X * Fᴴ).trace = X.trace - (K * X * Kᴴ).trace := by
    rw [trace_mul_cycle, ← hf, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      trace_mul_cycle K X Kᴴ]
  rw [hT, binChannel_branch_apply, binChannel_branch_apply, hl, hm]

omit [DecidableEq W] in
/-- Domination need only hold after the specified channel. -/
theorem binChannel_post (U : CPTPMap D G) (hA : IsQuantumState A)
    (hB : IsQuantumState B) {c : ℝ} (hc : 1 ≤ c)
    (hgram : Jᴴ * J = Vᴴ * V) (hk : K * J = V)
    (hK : (1 - K * Kᴴ).PosSemidef)
    (hdom : ((c:ℂ) • B - U.apply (K * A * Kᴴ)).PosSemidef) :
    ∃ T : CPTPMap H G, (∀ X : Sq W, T.apply (J * X * Jᴴ) = U.apply (V * X * Vᴴ)) ∧
      LoewnerLE (T.apply A) ((c:ℂ) • B) := by
  obtain ⟨R, hr, he⟩ := binChannel_normalize hB hdom
  obtain ⟨T, ht⟩ := binChannel_post_fill U hK hr
  refine ⟨T, fun X => ?_, ?_⟩
  · obtain ⟨hm, htr⟩ := binChannel_intersection hk hgram X
    rw [ht, hm, htr, sub_self, zero_smul, add_zero]
  · rw [trace_sub, trace_smul, smul_eq_mul, hB.2, mul_one, U.apply_trace] at he
    unfold LoewnerLE
    rw [ht, hA.2, ← sub_sub, ← he, ← sub_smul,
      show (c:ℂ) - (K * A * Kᴴ).trace - (1 - (K * A * Kᴴ).trace) = (c:ℂ) - 1 by ring]
    exact hr.1.smul (show (0:ℂ) ≤ (c:ℂ) - 1 by exact_mod_cast sub_nonneg.mpr hc)

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Discard the environmental factor. -/
def binChannel_drop (G E : Type) [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E] :
    CPTPMap (G × E) G :=
  CPTPMap.ofIsometry (env := E) (1 : Matrix (G × E) (G × E) ℂ) (by simp)

lemma binChannel_drop_apply (X : Sq (G × E)) (i j : G) :
    (binChannel_drop G E).apply X i j = ∑ e : E, X (i,e) (j,e) := by
  rw [binChannel_drop, CPTPMap.ofIsometry_apply]
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem binChannel_drop_tensor (X : Sq G) (Y : Sq E) :
    (binChannel_drop G E).apply (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  rw [binChannel_drop_apply]
  simp only [kroneckerMap_apply, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, mul_comm]

lemma binChannel_drop_iso {V : Matrix (G × E) W ℂ} (hV : Vᴴ * V = 1) (X : Sq W) :
    (binChannel_drop G E).apply (V * X * Vᴴ) = (CPTPMap.ofIsometry V hV).apply X := by
  ext i j
  rw [binChannel_drop_apply, CPTPMap.ofIsometry_apply]


omit [Fintype G] [DecidableEq G] in
theorem binChannel_target_pd (E : Type) [Fintype E] [DecidableEq E]
    (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c:ℂ) • (B ⊗ₖ (1 : Sq E))).PosDef :=
  (hB.kronecker PosDef.one).smul (show (0:ℂ) < (c:ℂ) by exact_mod_cast hc)

theorem binChannel_factor (E : Type) [Fintype E] [Nonempty E]
    {c : ℝ} (hc : 1 ≤ c) : 1 ≤ c * Fintype.card E := by
  have hn : (1:ℝ) ≤ Fintype.card E := by
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  exact one_le_mul_of_one_le_of_one_le hc hn

/-- A uniform bound before discarding the environment incurs its dimension
    as an explicit factor. A direct marginal bound can use binChannel_post. -/
theorem binChannel_env [Nonempty E] {V : Matrix (G × E) W ℂ} {K : Matrix (G × E) H ℂ}
    (hA : IsQuantumState A) (hB : IsQuantumState B) {c : ℝ} (hc : 1 ≤ c)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1) (hk : K * J = V)
    (hK : (1 - K * Kᴴ).PosSemidef)
    (hdom : ((c:ℂ) • (B ⊗ₖ (1 : Sq E)) - K * A * Kᴴ).PosSemidef) :
    ∃ T : CPTPMap H G, (∀ X : Sq W, T.apply (J * X * Jᴴ) =
      (CPTPMap.ofIsometry V hV).apply X) ∧
      LoewnerLE (T.apply A) (((c * Fintype.card E : ℝ):ℂ) • B) := by
  have h := (binChannel_drop G E).apply_posSemidef hdom
  rw [CPTPMap.apply_sub, CPTPMap.apply_smul, binChannel_drop_tensor, trace_one,
    smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
  obtain ⟨T, ht, he⟩ := binChannel_post (binChannel_drop G E) hA hB (binChannel_factor E hc)
    (hJ.trans hV.symm) hk hK h
  exact ⟨T, fun X => (ht X).trans (binChannel_drop_iso hV X), he⟩

end QuantumCommon
