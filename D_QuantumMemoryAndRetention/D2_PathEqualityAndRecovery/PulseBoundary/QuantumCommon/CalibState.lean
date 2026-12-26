import QuantumCommon.CalibMix

/-! Eventual positivity of calibrated rows with possibly singular target states. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]

def calibPiece (Y F : τ → Matrix ι ι ℂ) (Q : Matrix τ τ ℝ) (f : τ → ℝ)
    (r : ℝ) (i j : τ) : Matrix ι ι ℂ :=
  ((r : ℂ) • Y i + ((Q i j - (1 : Matrix τ τ ℝ) i j : ℝ) : ℂ) • Y j) +
    ((r : ℂ) • Y i + ((-(Q i j) * f j : ℝ) : ℂ) • F j)

omit [Fintype ι] [DecidableEq ι] in
theorem calib_piece_sum (Y F : τ → Matrix ι ι ℂ) (P : Matrix τ τ ℝ) (f : τ → ℝ)
    (r : ℝ) (hr : (∑ _j : τ, (r : ℂ)) + (∑ _j : τ, (r : ℂ)) = 1) (i : τ) :
    (∑ j, calibPiece Y F P⁻¹ f r i j) = calibratedRows Y F P f i := by
  have hY : (∑ j, ((1 : Matrix τ τ ℝ) i j : ℂ) • Y j) = Y i :=
    congrFun (report_mix_id Y) i
  have hs : (∑ _j : τ, (r : ℂ) • Y i) + (∑ _j : τ, (r : ℂ) • Y i) = Y i := by
    rw [← Finset.sum_smul, ← add_smul, hr, one_smul]
  simp only [calibPiece, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    neg_mul, neg_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, calibratedRows, reportMix, smul_sub, smul_smul, hY]
  have helper (A B C D : Matrix ι ι ℂ) (e : A + A = D) :
      A + (B - D) + (A + -C) = B - C := by rw [← e]; abel
  exact helper _ _ _ _ hs

theorem calib_piece_pos {Y F : τ → Matrix ι ι ℂ}
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (hs : ∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    {P : ℕ → Matrix τ τ ℝ} {f : ℕ → τ → ℝ}
    (hp : Tendsto P atTop (𝓝 1)) (h0 : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∀ i j, (P n)⁻¹ i j ≠ 0 →
      LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    {r : ℝ} (hr : 0 < r) (i j : τ) :
    ∀ᶠ n in atTop, (calibPiece Y F (P n)⁻¹ (f n) r i j).PosSemidef := by
  by_cases h : LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin
  · have ht : Tendsto (fun n => -((P n)⁻¹ i j) * f n j) atTop (𝓝 0) := by
      have hc : Continuous (fun A : Matrix τ τ ℝ => A i j) := by fun_prop
      simpa [Function.comp_def] using
        (hc.continuousAt.tendsto.comp (calib_report_inv hp)).neg.mul (h0 j)
    exact ((calib_small (hy j).1 (hy i).1 h hr (calib_inverse_entry hp i j)).and
      (calib_small (hf j).1 (hy i).1 ((hs j).trans h) hr ht)).mono
      (fun _ hh => hh.1.add hh.2)
  · have hij : i ≠ j := by rintro rfl; exact h le_rfl
    filter_upwards [hm] with n hn
    have he := not_ne_iff.mp (mt (hn i j) h)
    have hh := (hy i).1.smul (show (0:ℂ) ≤ r by exact_mod_cast hr.le)
    simpa [calibPiece, he, Matrix.one_apply_ne hij] using hh.add hh

theorem calibration_psd {Y F : τ → Matrix ι ι ℂ}
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (hs : ∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    {P : ℕ → Matrix τ τ ℝ} {f : ℕ → τ → ℝ}
    (hp : Tendsto P atTop (𝓝 1)) (h0 : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∀ i j, (P n)⁻¹ i j ≠ 0 →
      LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    ∀ᶠ n in atTop, ∀ i, (calibratedRows Y F (P n) (f n) i).PosSemidef := by
  apply eventually_all.mpr
  intro i
  have : Nonempty τ := ⟨i⟩
  have hc := Fintype.card_pos (α := τ)
  let r : ℝ := 1 / (2 * Fintype.card τ)
  have hr : 0 < r := by unfold r; positivity
  have ht : (∑ _j : τ, (r : ℂ)) + (∑ _j : τ, (r : ℂ)) = 1 := by
    have he : (Fintype.card τ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r]
    push_cast
    field_simp
    ring
  filter_upwards [eventually_all.mpr (fun j => calib_piece_pos hy hf hs hp h0 hm hr i j)]
    with n hn
  rw [← calib_piece_sum Y F (P n) (f n) r ht i]
  exact Matrix.posSemidef_sum _ (fun j _ => hn j)

end QuantumCommon
