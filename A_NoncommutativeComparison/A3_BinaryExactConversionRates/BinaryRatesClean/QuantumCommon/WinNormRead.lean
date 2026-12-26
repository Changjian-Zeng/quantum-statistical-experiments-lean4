import QuantumCommon.WinProj

/-! Scalar tests for an arbitrary density matrix and a pure anchor.
    No invertibility of the density matrix is assumed. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}

omit [Fintype U] in
theorem winNorm_shift_pos (ha : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (A + t • (1 : Sq U)).PosDef := by
  rw [add_comm]
  exact (PosDef.one.smul ht).add_posSemidef ha

theorem winNorm_read_inv (ha : A.PosSemidef) (J : Matrix U Unit ℂ)
    {t : ℝ} (ht : 0 < t) :
    winRead A J t⁻¹ = t * ((Jᴴ * (A + t • (1 : Sq U))⁻¹ * J) () ()).re := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (t:ℂ) • (1 + ((t⁻¹:ℝ):ℂ) • A) = A + t • (1 : Sq U) := by
    rw [smul_add, Complex.ofReal_inv, smul_inv_smul₀ ht', add_comm]
    congr 1
  have hi : (1 + ((t⁻¹:ℝ):ℂ) • A)⁻¹ = (t:ℂ) • (A + t • (1 : Sq U))⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, ← Matrix.smul_mul, he, Matrix.mul_nonsing_inv _
      (Matrix.isUnit_iff_isUnit_det _ |>.mp (winNorm_shift_pos ha ht).isUnit)]
  rw [winRead, hi, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem winNorm_one_iff {M N : Sq Unit} (hm : M.PosSemidef) (hn : N.PosSemidef) :
    (M - N).PosSemidef ↔ (N () ()).re ≤ (M () ()).re := by
  have h₁ := (Complex.nonneg_iff.mp (hm.diag_nonneg (i := ()))).2
  have h₂ := (Complex.nonneg_iff.mp (hn.diag_nonneg (i := ()))).2
  have e : M - N = (M () () - N () ()) • (1 : Sq Unit) := by
    ext i j : 1
    cases i
    cases j
    simp
  constructor
  · intro h
    have h' := (Complex.nonneg_iff.mp (h.diag_nonneg (i := ()))).1
    simpa only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using h'
  · intro h
    rw [e]
    apply PosSemidef.one.smul
    rw [Complex.nonneg_iff, Complex.sub_re, Complex.sub_im, ← h₁, ← h₂]
    exact ⟨sub_nonneg.mpr h, (sub_self _).symm⟩

theorem winNorm_test_iff (ha : A.PosSemidef) (hb : B.PosSemidef)
    (J : Matrix U Unit ℂ) (L : Matrix V Unit ℂ) {t : ℝ} (ht : 0 < t) :
    (Jᴴ * (A + t • (1 : Sq U))⁻¹ * J - Lᴴ * (B + t • (1 : Sq V))⁻¹ * L).PosSemidef ↔
      winRead B L t⁻¹ ≤ winRead A J t⁻¹ := by
  rw [winNorm_one_iff ((winNorm_shift_pos ha ht).inv.posSemidef.conjTranspose_mul_mul_same J)
      ((winNorm_shift_pos hb ht).inv.posSemidef.conjTranspose_mul_mul_same L),
    winNorm_read_inv ha J ht, winNorm_read_inv hb L ht, mul_le_mul_iff_right₀ ht]

theorem winRead_exact_iff (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) :
    Exact ![A, J*Jᴴ] ![B, L*Lᴴ] ↔
    ∀ v : ℝ, 0 < v → winRead B L v ≤ winRead A J v := by
  rw [binPure_iff ha hb hj hl]
  constructor
  · intro h v hv
    have hr := (winNorm_test_iff ha.1 hb.1 J L (inv_pos.mpr hv)).mp
      (h _ (inv_pos.mpr hv))
    simpa only [inv_inv] using hr
  · intro h t ht
    exact (winNorm_test_iff ha.1 hb.1 J L ht).mpr (h _ (inv_pos.mpr ht))

end QuantumCommon
