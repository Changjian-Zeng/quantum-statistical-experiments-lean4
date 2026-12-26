import QuantumCommon.Control
import QuantumCommon.SignedTest
import QuantumCommon.CalibBound

/-! A returned auxiliary state cannot amplify a likelihood ratio. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology

variable {ι ο α : Type} [Fintype ι] [Fintype ο] [Fintype α]
  [DecidableEq ι] [DecidableEq ο] [DecidableEq α]

/-- If a common positive operation scales two comparable states by t and s,
iteration forces t ≤ s. No division by s is used. -/
theorem comparable_scale {R S : Matrix α α ℂ} (hr : IsQuantumState R)
    (hs : IsFaithfulState S) {t s : ℝ} (h0 : 0 ≤ s)
    (step : ∀ x y : ℝ, (x : ℂ) • R ≤ (y : ℂ) • S →
      ((x*t : ℝ) : ℂ) • R ≤ ((y*s : ℝ) : ℂ) • S) : t ≤ s := by
  have htop : LinearMap.range S.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hs.1.isUnit)
  obtain ⟨c,_,hc⟩ := calib_dominated hr.1 hs.1.posSemidef (by rw [htop]; exact le_top)
  have hi (n : ℕ) : ((t^n : ℝ) : ℂ) • R ≤ ((c*s^n : ℝ) : ℂ) • S := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact step _ _ ih
  by_contra! h
  have ht := lt_of_le_of_lt h0 h
  have hlim : Tendsto (fun n : ℕ => c * (s/t)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 ht.le)
        ((div_lt_one ht).mpr h)).const_mul c
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hu := loewnerLE_trace_re (hi n)
  rw [Matrix.trace_smul,Matrix.trace_smul,hr.2,hs.2,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,Complex.ofReal_re,Complex.ofReal_re] at hu
  change c * (s/t)^n < 1 at hn
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos ht _)] at hn
  exact hn.not_ge hu

/-- Compare two exact independent-return branches on the same ordinary input. -/
theorem common_input_equal {X : Matrix ι ι ℂ} {U V : Matrix ο ο ℂ}
    {R S : Matrix α α ℂ} (hx : IsQuantumState X)
    (hu : IsQuantumState U) (hv : IsQuantumState V)
    (hr : IsQuantumState R) (hs : IsFaithfulState S)
    (Φ : CPTPMap (α × ι) (α × ο))
    (hu' : Φ.apply (R ⊗ₖ X) = R ⊗ₖ U)
    (hv' : Φ.apply (S ⊗ₖ X) = S ⊗ₖ V) : U = V := by
  by_contra hne
  obtain ⟨E,he,hgt⟩ := binary_distinguish hu hv hne
  apply hgt.not_ge
  apply comparable_scale hr hs (he.prob hv).1
  intro x y hxy
  have hd := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hxy)).kronecker hx.1
  have hh : ((y : ℂ) • S - (x : ℂ) • R) ⊗ₖ X =
      (y : ℂ) • (S ⊗ₖ X) - (x : ℂ) • (R ⊗ₖ X) := by
    rw [← Matrix.smul_kronecker, ← Matrix.smul_kronecker]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sub_apply, kronecker_apply, sub_mul]
  rw [hh] at hd
  have hΦ := Φ.apply_posSemidef hd
  rw [CPTPMap.apply_sub, CPTPMap.apply_smul, CPTPMap.apply_smul,hv',hu'] at hΦ
  have hE : (CFC.sqrt E)ᴴ * CFC.sqrt E = E := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self E he.1.nonneg
  have heff := (weightedBranch (CPTPMap.id α) (CFC.sqrt E)).apply_posSemidef hΦ
  rw [CPMap.apply_sub,CPMap.apply_smul,CPMap.apply_smul,weightedBranch_apply,
    weightedBranch_apply,hE,CPTPMap.id_apply,CPTPMap.id_apply,he.trace_real hv,
    he.trace_real hu,smul_smul,smul_smul] at heff
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  exact sub_nonneg.mp heff.nonneg

end QuantumCommon
