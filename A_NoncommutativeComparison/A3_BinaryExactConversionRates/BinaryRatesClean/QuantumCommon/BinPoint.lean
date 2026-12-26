import QuantumCommon.BinScreen
import QuantumCommon.BinRow

/-! At an unrestricted input anchor the endpoint z = 2 alone suffices. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 1300000

variable {I H G : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]

omit [DecidableEq H] [DecidableEq G] in
lemma binPoint_transfer {P : H → Sq I} {Q : G → Sq I}
    (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (hs : ∑ i, P i = ∑ i, Q i)
    {a : H → ℕ} {b : G → ℕ} {x : H → ℝ} {y : G → ℝ}
    {r : ℝ} (hr : 0 < r) (ha : ∀ i, 2^a i * r ≤ x i) (hb : ∀ i, y i ≤ 2^b i * r)
    (h : (binEval P (fun i => binSum 2 (a i)) -
      binEval Q (fun i => binSum 2 (b i+1))).PosSemidef) :
    ((1/2:ℝ) • binEval P x - binEval Q y).PosSemidef := by
  have hx (i : H) : r/2 + r/2 * binSum 2 (a i) ≤ (1/2) * x i := by
    have he := congrArg (fun s : ℝ => s * r) (binSum_power 2 (a i))
    linarith only [he, ha i]
  have hy (i : G) : y i ≤ r/2 + r/2 * binSum 2 (b i+1) := by
    have he := congrArg (fun s : ℝ => s * r) (binSum_power 2 (b i+1))
    rw [pow_succ] at he
    linarith only [he, hb i]
  have he := binEval_mono hp hx
  have hf := binEval_mono hq hy
  rw [binEval_affine, hs] at he
  rw [binEval_affine] at hf
  have hm := h.smul (show 0 ≤ r/2 by positivity)
  rw [smul_sub] at hm
  have hu : binEval P (fun i => (1/2) * x i) = (1/2:ℝ) • binEval P x := by
    simp only [binEval, mul_smul, smul_sum]
  rw [hu] at he
  convert (he.add hm).add hf using 1
  abel

lemma binPoint_inverse {A : Sq H} (ha : A.PosDef) (J : Matrix H I ℂ) :
    binEval (binEffects ((ha.1.eigenvectorUnitary : Sq H)ᴴ * J))
      (fun i => (ha.1.eigenvalues i)⁻¹) = Jᴴ * A⁻¹ * J := by
  let U : Sq H := ha.1.eigenvectorUnitary
  have he : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hf : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hg : realDiag ha.1.eigenvalues * realDiag (fun i => (ha.1.eigenvalues i)⁻¹) = 1 := by
    rw [realDiag, realDiag, diagonal_mul_diagonal]
    convert diagonal_one (n := H) (α := ℂ) using 2
    funext i
    simp only [Complex.ofReal_inv, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (ha.eigenvalues_pos i).ne')]
  have hi : A⁻¹ = U * realDiag (fun i => (ha.1.eigenvalues i)⁻¹) * Uᴴ := by
    apply inv_eq_right_inv
    calc
      _ = (U * realDiag ha.1.eigenvalues * Uᴴ) *
          (U * realDiag (fun i => (ha.1.eigenvalues i)⁻¹) * Uᴴ) :=
        congrArg (fun M => M * (U * realDiag (fun i => (ha.1.eigenvalues i)⁻¹) * Uᴴ))
          (spec_eq ha.1)
      _ = _ := by
        rw [Matrix.mul_assoc _ Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
          hf, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, hg, Matrix.mul_one, he]
  rw [binEffects_eval, hi]
  simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {A : Sq H} {R : Sq G} {V : Matrix G H ℂ}

/-- One spectral test yields domination on the full output before tracing
    out any environment. The input embedding here is the identity. -/
theorem binPoint_two (ha : A.PosDef) (hr : R.PosDef) (hv : Vᴴ * V = 1)
    {a : H → ℕ} {b : G → ℕ} {r : ℝ} (hpos : 0 < r)
    (hx : ∀ i, 2^a i * r ≤ (ha.1.eigenvalues i)⁻¹)
    (hy : ∀ i, (hr.1.eigenvalues i)⁻¹ ≤ 2^b i * r)
    (h : (binEval (binEffects ((ha.1.eigenvectorUnitary : Sq H)ᴴ * (1 : Sq H)))
        (fun i => binSum 2 (a i)) -
      binEval (binEffects ((hr.1.eigenvectorUnitary : Sq G)ᴴ * V))
        (fun i => binSum 2 (b i+1))).PosSemidef) :
    (R - (2:ℂ) • (V * A * Vᴴ)).PosSemidef := by
  have hs : ∑ i, binEffects ((ha.1.eigenvectorUnitary : Sq H)ᴴ * (1 : Sq H)) i =
      ∑ i, binEffects ((hr.1.eigenvectorUnitary : Sq G)ᴴ * V) i := by
    have he : (ha.1.eigenvectorUnitary : Sq H) * (ha.1.eigenvectorUnitary : Sq H)ᴴ = 1 :=
      Unitary.coe_mul_star_self _
    have hf : (hr.1.eigenvectorUnitary : Sq G) * (hr.1.eigenvectorUnitary : Sq G)ᴴ = 1 :=
      Unitary.coe_mul_star_self _
    rw [binEffects_sum, binEffects_sum, Matrix.mul_one, conjTranspose_conjTranspose, he,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ V, hf, Matrix.one_mul, hv]
  have hm := binPoint_transfer (binEffects_psd _) (binEffects_psd _) hs hpos hx hy h
  rw [binPoint_inverse ha, binPoint_inverse hr, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one] at hm
  have he : (2:ℂ) • (V * A) * ((1/2:ℝ) • A⁻¹) = V := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp ha.isUnit), Matrix.mul_one]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hd := binRow_schur hr hm _ he
  rwa [Matrix.smul_mul] at hd

theorem binPoint (ha : A.PosDef) (hr : R.PosDef) (hv : Vᴴ * V = 1)
    {K : ℕ} (hs : BinScreen A R 1 V K) :
    (R - (2:ℂ) • (V * A * Vᴴ)).PosSemidef := by
  obtain ⟨_, _, a, b, r, hp, _, _, hx, hy, h⟩ := hs
  exact binPoint_two ha hr hv hp hx hy (h 2 (by norm_num) le_rfl)

end QuantumCommon
