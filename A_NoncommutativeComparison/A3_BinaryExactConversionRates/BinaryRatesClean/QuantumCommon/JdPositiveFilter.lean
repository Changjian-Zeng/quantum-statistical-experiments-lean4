import QuantumCommon.JdPositiveNorm

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I] {U P : Sq I} {b : ℝ} {l : ℕ}

theorem jdPositive_smul (V : Sq I) (c : ℝ) (d : ℕ) :
    (c • V)^d = c^d • V^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ c, pow_succ V]

/-- For the very same normalized power one has public identity, positivity,
    contractivity, a private operator bound and the Euclidean estimate. -/
theorem jdPositive_filter (hp : P.IsHermitian) (he : P*P = P) (hs : JdSector P U b)
    (hb : 2 ≤ jdPeak b l) (d : ℕ) :
    let T := ((jdPeak b l)⁻¹ • jdPositive U l)^d
    T * P = P ∧ 0 ≤ T ∧ T ≤ 1 ∧
      0 ≤ T - P ∧ T - P ≤ ((2:ℝ)⁻¹)^d • (1-P) ∧
      (1-Tᴴ*T).PosSemidef ∧
      ∀ x : I → ℂ, jdGramSize ((T * (1-P)) *ᵥ x) ≤ ((2:ℝ)⁻¹)^d * jdGramSize x := by
  have hb' : 1 ≤ jdPeak b l := by linarith
  have hv := jdPositive_pow hp he (jdPositive_iter hp he hs l) d
  have hh := jdPositive_scale hp he hv (one_le_pow₀ hb')
  have hle : (jdPeak b l)⁻¹^d ≤ ((2:ℝ)⁻¹)^d :=
    pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
      (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hb) d
  have hd (A : Sq I) (c : ℝ) : ((c:ℂ) • A) = c • A := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  dsimp only at hh ⊢
  rw [inv_pow] at hle
  rw [hd, hd] at hh
  rw [jdPositive_smul, inv_pow]
  obtain ⟨a,b',c,e,f,g,h⟩ := hh
  exact ⟨a,b',c,e,f.trans (smul_le_smul_of_nonneg_right hle
    (sub_nonneg.mpr (jdPositive_proj hp he).2)),g,
    fun x => (h x).trans (mul_le_mul_of_nonneg_right hle (jdGram_size_nonneg _))⟩

end QuantumCommon
