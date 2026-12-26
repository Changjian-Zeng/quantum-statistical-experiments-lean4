import QuantumCommon.CalibFinal

/-! A finite sufficient test for a numerical report matrix.
Only negative coefficients in the corrected target require an order bound. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]

def negativeContribution (a c : ℝ) : ℝ := max (-a) 0 * c

omit [DecidableEq ι] [Fintype ι] in
theorem compensate_negative {A Y : Matrix ι ι ℂ} (ha : A.PosSemidef) (a c : ℝ)
    (hc : a < 0 → A ≤ (c : ℂ) • Y) :
    ((negativeContribution a c : ℂ) • Y + (a : ℂ) • A).PosSemidef := by
  rcases lt_or_ge a 0 with h|h
  · have hp : LoewnerLE ((-a : ℝ) • A) ((-a : ℝ) • ((c : ℂ) • Y)) := by
      simpa only [Complex.coe_smul] using loewnerLE_smul_of_nonneg (neg_nonneg.mpr h.le) (hc h)
    rw [negativeContribution, max_eq_left (neg_nonneg.mpr h.le)]
    simpa only [LoewnerLE, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      smul_smul, neg_mul, neg_smul, sub_neg_eq_add] using hp
  · simp only [negativeContribution, max_eq_right (neg_nonpos.mpr h),zero_mul,
      Complex.ofReal_zero,zero_smul,zero_add]
    exact ha.smul (show (0:ℂ) ≤ a by exact_mod_cast h)

/-- An explicit row bound with separate constants for the target and fallback. -/
def correctionSum (C D P : Matrix τ τ ℝ) (f : τ → ℝ) (i : τ) : ℝ :=
  ∑ j, (negativeContribution (P⁻¹ i j - (1 : Matrix τ τ ℝ) i j) (C i j) +
    negativeContribution (-(P⁻¹ i j) * f j) (D i j))

omit [DecidableEq ι] in
theorem finite_row_positive {Y F : τ → Matrix ι ι ℂ}
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (P C D : Matrix τ τ ℝ) (f : τ → ℝ) (i : τ)
    (hc : ∀ j, P⁻¹ i j - (1 : Matrix τ τ ℝ) i j < 0 → Y j ≤ (C i j : ℂ) • Y i)
    (hd : ∀ j, -(P⁻¹ i j) * f j < 0 → F j ≤ (D i j : ℂ) • Y i)
    (hs : correctionSum C D P f i ≤ 1) :
    (calibratedRows Y F P f i).PosSemidef := by
  let a := fun j => P⁻¹ i j - (1 : Matrix τ τ ℝ) i j
  let b := fun j => -(P⁻¹ i j) * f j
  let w := fun j => negativeContribution (a j) (C i j) + negativeContribution (b j) (D i j)
  have hpiece (j : τ) :
      ((w j : ℂ) • Y i + (a j : ℂ) • Y j + (b j : ℂ) • F j).PosSemidef := by
    have h1 := compensate_negative (ha := (hy j).1) (a j) (C i j) (hc j)
    have h2 := compensate_negative (ha := (hf j).1) (b j) (D i j) (hd j)
    convert h1.add h2 using 1
    rw [show w j = _ + _ from rfl, Complex.ofReal_add, add_smul]
    abel
  have hrest : (0:ℂ) ≤ ((1 - correctionSum C D P f i : ℝ) : ℂ) := by
    exact_mod_cast sub_nonneg.mpr hs
  have hp := ((hy i).1.smul hrest).add
    (Matrix.posSemidef_sum Finset.univ (fun j _ => hpiece j))
  have hY : (∑ j, ((1 : Matrix τ τ ℝ) i j : ℂ) • Y j) = Y i :=
    congrFun (report_mix_id Y) i
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum] at hp
  change (((1 - correctionSum C D P f i : ℝ) : ℂ) • Y i +
    ((correctionSum C D P f i : ℂ) • Y i + ∑ j, (a j : ℂ) • Y j +
      ∑ j, (b j : ℂ) • F j)).PosSemidef at hp
  rw [← add_assoc, ← add_assoc, ← add_smul, ← Complex.ofReal_add,
    sub_add_cancel, Complex.ofReal_one, one_smul] at hp
  simp only [a, b, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, hY,
    Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, neg_smul,
    Finset.sum_neg_distrib] at hp
  rw [add_sub_cancel, ← sub_eq_add_neg] at hp
  simpa only [calibratedRows, reportMix, smul_sub, smul_smul, Finset.sum_sub_distrib] using hp

omit [DecidableEq ι] in
/-- If all rows satisfy the explicit bound, the finite inverse already gives
simultaneous valid preparations. No limit or threshold search is needed. -/
theorem finite_calibration {Y F : τ → Matrix ι ι ℂ}
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (P C D : Matrix τ τ ℝ) (f : τ → ℝ)
    (hu : IsUnit P.det) (hw : ∀ i, (∑ j, P i j) + f i = 1)
    (hc : ∀ i j, P⁻¹ i j - (1 : Matrix τ τ ℝ) i j < 0 → Y j ≤ (C i j : ℂ) • Y i)
    (hd : ∀ i j, -(P⁻¹ i j) * f j < 0 → F j ≤ (D i j : ℂ) • Y i)
    (hs : ∀ i, correctionSum C D P f i ≤ 1) :
    (∀ i, IsQuantumState (calibratedRows Y F P f i)) ∧
    ∀ i, (∑ j, (P i j : ℂ) • calibratedRows Y F P f j) + (f i : ℂ) • F i = Y i :=
  ⟨fun i => ⟨finite_row_positive hy hf P C D f i (hc i) (hd i) (hs i),
      calibration_trace P f hy hf hu hw i⟩,
    calibration_identity Y F P f hu⟩

end QuantumCommon
