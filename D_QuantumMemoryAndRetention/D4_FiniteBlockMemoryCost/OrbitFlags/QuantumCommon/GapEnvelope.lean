import QuantumCommon.MeanData
import QuantumCommon.MeanTrace
import QuantumCommon.GapMoment

/-! Domination of a family of exponential weights by a common profile. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq E]
    {v : B → E → ℂ} {p l : B → ℝ} {P Q : Matrix E E ℂ} {s : ℝ}

private def gap_join (W : B → Matrix E E ℂ) :
    Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ where
  toFun X := ∑ b, X b b • W b
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_eq_mul, mul_smul]

omit [DecidableEq E] [Fintype E] in
private theorem gap_join_positive {W : B → Matrix E E ℂ} (hw : ∀ b, (W b).PosSemidef)
    (X : Matrix B B ℂ) (hx : X.PosSemidef) : (gap_join W X).PosSemidef := by
  change (∑ b, X b b • W b).PosSemidef
  exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg (fun b _ =>
    ((hw b).smul (hx.diag_nonneg (i := b))).nonneg))

omit [DecidableEq E] [Fintype E] in
private theorem gap_join_diag [DecidableEq B] (W : B → Matrix E E ℂ) (a : B → ℝ) :
    gap_join W (pairField 1 a) = ∑ b, (a b : ℂ) • W b := by
  simp [pairField, gap_join]

/-- Any family of positive atoms yields a lower bound for the entire mean,
even if some atoms have zero weight at one endpoint. -/
theorem gap_atomic_mean (W : B → Matrix E E ℂ) (a d : B → ℝ)
    (hw : ∀ b, (W b).PosSemidef) (ha : ∀ b, 0 ≤ a b) (hd : ∀ b, 0 ≤ d b)
    (hP : ∑ b, (a b : ℂ) • W b = P) (hQ : ∑ b, (d b : ℂ) • W b = Q)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ N, HasMean P Q s N ∧ (∑ b, (edgeSeg (a b) (d b) s : ℂ) • W b) ≤ N := by
  classical
  have he := (gap_join_diag W a).trans hP
  have hf := (gap_join_diag W d).trans hQ
  have hp : P.PosSemidef := he ▸ gap_join_positive hw _ (pairField_psd 1 ha)
  have hq : Q.PosSemidef := hf ▸ gap_join_positive hw _ (pairField_psd 1 hd)
  obtain ⟨N, hn⟩ := hasMean_exists hp hq s
  refine ⟨N, hn, ?_⟩
  obtain ⟨V, c, f, hv, hc, hd', hp', hq', rfl⟩ := hn
  have hh := path_data (gap_join W) (gap_join_positive hw) ha hd hv hc hd'
    (he.trans hp') (hf.trans hq') hs
  rw [operatorPath, operatorPath, gap_join_diag] at hh
  exact sub_nonneg.mp hh.nonneg

private theorem gap_edge_exp (x y t : ℝ) (hx : 0 < x) :
    edgeSeg x (x * Real.exp y) t = x * Real.exp (t * y) := by
  rw [edgeSeg, ite_eq_left ⟨hx, mul_pos hx (Real.exp_pos _)⟩, mul_div_cancel_left₀ _ hx.ne',
    Real.log_exp]

/-- Each residual is assigned its own label and vanishes on the common
path, including the two boundary parameters. -/
theorem gap_envelope_matrix (hp : ∀ b, 0 < p b)
    (hm : ∑ b, (p b : ℂ) • vecProj (v b) ≤ P)
    (hn : ∑ b, ((p b * Real.exp (l b) : ℝ) : ℂ) • vecProj (v b) ≤ Q)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ N, HasMean P Q s N ∧
      (∑ b, ((p b * Real.exp (s * l b) : ℝ) : ℂ) • vecProj (v b)) ≤ N := by
  let X := ∑ b, (p b : ℂ) • vecProj (v b)
  let Y := ∑ b, ((p b * Real.exp (l b) : ℝ) : ℂ) • vecProj (v b)
  let W : B ⊕ Bool → Matrix E E ℂ := Sum.elim (fun b => vecProj (v b))
    (fun i => if i then Q - Y else P - X)
  let a : B ⊕ Bool → ℝ := Sum.elim p (fun i => if i then 0 else 1)
  let d : B ⊕ Bool → ℝ := Sum.elim (fun b => p b * Real.exp (l b))
    (fun i => if i then 1 else 0)
  have hw : ∀ b, (W b).PosSemidef := by
    rintro (b | i)
    · exact vecProj_posSemidef _
    · cases i
      · exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hm)
      · exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hn)
  have ha : ∀ b, 0 ≤ a b := by
    rintro (b | i)
    · exact (hp b).le
    · cases i <;> simp [a]
  have hd : ∀ b, 0 ≤ d b := by
    rintro (b | i)
    · exact (mul_pos (hp b) (Real.exp_pos _)).le
    · cases i <;> simp [d]
  have hP : ∑ b, (a b : ℂ) • W b = P := by
    simp [Fintype.sum_sum_type, W, a, X]
  have hQ : ∑ b, (d b : ℂ) • W b = Q := by
    simp [Fintype.sum_sum_type, W, d, Y, -Complex.ofReal_mul, -Complex.ofReal_exp]
  obtain ⟨N, hN, hle⟩ := gap_atomic_mean W a d hw ha hd hP hQ hs
  refine ⟨N, hN, ?_⟩
  have h0 : edgeSeg 0 1 s = 0 := by simp [edgeSeg]
  have h1 : edgeSeg 1 0 s = 0 := by simp [edgeSeg]
  simpa [Fintype.sum_sum_type, W, a, d, h0, h1, gap_edge_exp, hp,
    -Complex.ofReal_mul, -Complex.ofReal_exp] using hle

/-- Unit vectors need neither orthogonality nor linear independence, and
their weights need not sum to one. -/
theorem gap_envelope (hv : ∀ b, ∑ t, ‖v b t‖ ^ 2 = 1) (hp : ∀ b, 0 < p b)
    (hm : ∑ b, (p b : ℂ) • vecProj (v b) ≤ P)
    (hn : ∑ b, ((p b * Real.exp (l b) : ℝ) : ℂ) • vecProj (v b) ≤ Q)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∑ b, p b * Real.exp (s * l b) ≤ commonProfile P Q s := by
  obtain ⟨N, hN, hle⟩ := gap_envelope_matrix hp hm hn hs
  have ht := loewnerLE_trace_re ((loewnerLE_iff_le _ _).mpr hle)
  rw [hasMean_trace hN hs] at ht
  simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, vecProj_trace,
    ← Complex.ofReal_sum, hv, Complex.ofReal_one, mul_one, Complex.ofReal_re] using ht

end QuantumCommon
