import QuantumCommon.WinMomentPower

/-! Dyadic lower spectral bound on the support of a singular state. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A : Sq I}

theorem winMoment_support (ha : A.PosSemidef) :
    ∃ a : ℝ, 0 < a ∧ (A - (a:ℂ) • binFlagProj A).PosSemidef := by
  have h : LinearMap.range (binFlagProj A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    obtain ⟨R,hr⟩ := binFlagProj_factor A
    rw [hr]
    rintro _ ⟨v,rfl⟩
    exact ⟨R *ᵥ v, Matrix.mulVec_mulVec _ _ _⟩
  obtain ⟨t,ht⟩ := domain_of_range (binFlagProj_effect A).1 ha h
  refine ⟨Real.exp (-t),Real.exp_pos _,?_⟩
  have hh := ht.smul (show (0:ℂ) ≤ (Real.exp (-t):ℂ) by exact_mod_cast (Real.exp_pos _).le)
  rwa [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_smul] at hh

theorem winMoment_support_power {a : ℝ} (hp : 0 < a)
    (hs : (A - (a:ℂ) • binFlagProj A).PosSemidef) (n : ℕ) :
    (tensorPowerMat A n - ((a^n:ℝ):ℂ) • binFlagProj (tensorPowerMat A n)).PosSemidef := by
  have he : tensorPowerMat ((a:ℂ) • binFlagProj A) n =
      ((a^n:ℝ):ℂ) • tensorPowerMat (binFlagProj A) n := by
    ext x y : 1
    simp only [tensorPowerMat_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  rw [binFlagProj_power, ← he]
  exact indexOrder_tensor_mono
    ((binFlagProj_effect A).1.smul (show (0:ℂ) ≤ (a:ℂ) by exact_mod_cast hp.le)) hs n

theorem winMoment_compress {U : Matrix I H ℂ} {a : ℝ}
    (hs : (A - (a:ℂ) • binFlagProj A).PosSemidef)
    (hf : U * Uᴴ * A = A) (hu : (Uᴴ * A * U).PosDef) :
    (Uᴴ * A * U - (a:ℂ) • (1 : Sq H)).PosSemidef := by
  have he : Uᴴ * binFlagProj A * U = 1 := by
    apply hu.isUnit.mul_right_cancel
    rw [Matrix.one_mul]
    calc
      _ = Uᴴ * (binFlagProj A * (U * Uᴴ * A)) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hf,binFlagProj_fix]
  have h := hs.conjTranspose_mul_mul_same U
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, he] at h

theorem winMoment_support_width (ha : A.PosSemidef) :
    ∃ L : ℕ, ∀ (n : ℕ) (D : Type) [Fintype D] [DecidableEq D]
      (U : Matrix (Fin n → I) D ℂ), U * Uᴴ * tensorPowerMat A n = tensorPowerMat A n →
      ∀ hw : (Uᴴ * tensorPowerMat A n * U).PosDef,
        ∀ i, (hw.1.eigenvalues i)⁻¹ ≤ ((2:ℝ)^L)^n := by
  obtain ⟨a,hp,hs⟩ := winMoment_support ha
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt a⁻¹ (show (1:ℝ) < 2 by norm_num)
  refine ⟨L,?_⟩
  intro n D _ _ U hf hw i
  have hl := binPadding_eigen_lower hw.1
    (winMoment_compress (winMoment_support_power hp hs n) hf hw) i
  have hi := one_div_le_one_div_of_le (pow_pos hp n) hl
  rw [one_div, one_div, ← inv_pow] at hi
  exact hi.trans (pow_le_pow_left₀ (by positivity) hL.le n)

end QuantumCommon
