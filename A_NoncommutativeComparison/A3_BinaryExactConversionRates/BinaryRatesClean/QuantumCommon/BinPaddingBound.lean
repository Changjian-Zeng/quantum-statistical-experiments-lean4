import QuantumCommon.BinPadding

/-! A quantitative lower eigenvalue bound on the completed matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Finset
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {H D E : Type} [Fintype H] [Fintype D] [Fintype E]
  [DecidableEq H] [DecidableEq D] [DecidableEq E]
  {A : Sq H} {B : Sq D}

lemma binPadding_eigen_lower (hA : A.IsHermitian) {t : ℝ}
    (hs : (A - (t:ℂ) • (1 : Sq H)).PosSemidef) (i : H) :
    t ≤ hA.eigenvalues i := by
  let U : Sq H := hA.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he : Uᴴ * A * U = realDiag hA.eigenvalues := by
    calc
      _ = Uᴴ * (U * realDiag hA.eigenvalues * Uᴴ) * U :=
        congrArg (fun M => Uᴴ * M * U) (spec_eq hA)
      _ = _ := by
        rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul,
          Matrix.mul_assoc, hu, Matrix.mul_one]
  have h := (hs.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  rw [Matrix.mul_sub, Matrix.sub_mul, he, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hu, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, realDiag, diagonal_apply_eq, sub_nonneg] at h
  exact_mod_cast h

lemma binPadding_eigen_upper (hA : A.PosDef) (ht : A.trace = 1) (i : H) :
    hA.1.eigenvalues i ≤ 1 := by
  have h : ∑ i, hA.1.eigenvalues i = 1 := by
    have h' := congrArg Complex.re ht
    rw [hA.1.trace_eq_sum_eigenvalues, Complex.re_sum] at h'
    exact h'
  exact (single_le_sum (f := hA.1.eigenvalues)
    (fun j _ => (hA.eigenvalues_pos j).le) (mem_univ i)).trans h.le

lemma binPadding_drop_one (D E : Type) [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] :
    (binChannel_drop D E).apply 1 = (Fintype.card E:ℂ) • (1 : Sq D) := by
  simpa only [one_kronecker_one, trace_one] using
    binChannel_drop_tensor (1 : Sq D) (1 : Sq E)

theorem binPadding_floor (hA : A.PosDef)
    {V : Matrix (D × E) H ℂ} (hV : Vᴴ * V = 1)
    (ht : (binChannel_drop D E).apply (V * A * Vᴴ) = B)
    {t : ℝ} (hp : 0 < t) (hs : (A - (t:ℂ) • (1 : Sq H)).PosSemidef)
    (hb : (B - ((t * Fintype.card E : ℝ):ℂ) • (1 : Sq D)).PosSemidef) :
    ∃ R : Sq (D × E), R.PosDef ∧ R * V = (4:ℂ) • (V * A) ∧
      ((5:ℂ) • B - (binChannel_drop D E).apply R).PosSemidef ∧
      (R - (t:ℂ) • (1 : Sq (D × E))).PosSemidef := by
  let R := (4:ℂ) • (V * A * Vᴴ) + (t:ℂ) • (1 - V * Vᴴ)
  have hh : ((4:ℂ) • A - (t:ℂ) • (1 : Sq H)).PosSemidef := by
    have h := (hA.posSemidef.smul (show (0:ℂ) ≤ 3 by norm_num)).add hs
    have e : (4:ℂ) • A = (3:ℂ) • A + A := by
      rw [show (4:ℂ) = 3 + 1 by norm_num, add_smul, one_smul]
    rwa [← add_sub_assoc, ← e] at h
  have hh' : (R - (t:ℂ) • (1 : Sq (D × E))).PosSemidef := by
    convert hh.mul_mul_conjTranspose_same V using 1
    unfold R
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, smul_sub]
    abel
  refine ⟨R, ?_, ?_, ?_, hh'⟩
  · have h := PosDef.posSemidef_add hh' (PosDef.one.smul (show (0:ℂ) < (t:ℂ) by exact_mod_cast hp))
    simpa only [sub_add_cancel] using h
  · have hz : (1 - V * Vᴴ) * V = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    unfold R
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hz, smul_zero, add_zero,
      Matrix.mul_assoc _ Vᴴ V, hV, Matrix.mul_one]
  · have h := ((binChannel_drop D E).apply_posSemidef
      (posSemidef_self_mul_conjTranspose V)).smul
        (show (0:ℂ) ≤ (t:ℂ) by exact_mod_cast hp.le)
    convert hb.add h using 1
    unfold R
    rw [CPTPMap.apply_add, CPTPMap.apply_smul, CPTPMap.apply_smul, ht,
      CPTPMap.apply_sub, binPadding_drop_one, smul_sub, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_natCast, ← sub_sub, ← sub_smul,
      show (5:ℂ) - 4 = 1 by norm_num, one_smul]
    abel

theorem binPadding_bound (hA : A.PosDef) (_hB : B.PosDef)
    (T : CPTPMap H D) (ht : T.apply A = B)
    {t : ℝ} (hp : 0 < t) (hs : (A - (t:ℂ) • (1 : Sq H)).PosSemidef)
    (hb : (B - ((t * Fintype.card (H × D) : ℝ):ℂ) • (1 : Sq D)).PosSemidef) :
    ∃ (V : Matrix (D × Fin (Fintype.card (H × D))) H ℂ) (hV : Vᴴ * V = 1)
      (R : Sq (D × Fin (Fintype.card (H × D)))),
      (∀ X, (CPTPMap.ofIsometry V hV).apply X = T.apply X) ∧ R.PosDef ∧
      R * V = (4:ℂ) • (V * A) ∧
      ((5:ℂ) • B - (binChannel_drop D _).apply R).PosSemidef ∧
      (R - (t:ℂ) • 1).PosSemidef := by
  obtain ⟨V, hv, he⟩ := binChannel_dilate T
  obtain ⟨R, hr⟩ := binPadding_floor hA hv ((he A).trans ht) hp hs
    (by simpa only [Fintype.card_fin] using hb)
  exact ⟨V, hv, R, fun X => (binChannel_drop_iso hv X).symm.trans (he X), hr⟩

end QuantumCommon
