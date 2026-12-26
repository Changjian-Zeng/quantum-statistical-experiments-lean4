import QuantumCommon.GapOne
import QuantumCommon.MeanData
import QuantumCommon.MeanTrace

/-! A lower bound on the exponential weight of a single branch. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {B E F : Type} [Fintype B] [DecidableEq B] [Fintype E]
    [Fintype F] [DecidableEq F] {P Q M : Matrix F F ℂ} {s : ℝ} {K : Matrix E F ℂ}
    {V : Matrix E B ℂ} {p l : B → ℝ}

omit [Fintype E] in
private theorem gap_lower_synthesis (V : Matrix E B ℂ) (p : B → ℝ) :
    V * pairField 1 p * Vᴴ = ∑ b, (p b : ℂ) • vecProj (Vᵀ b) := by
  rw [pairField, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecProj_apply,
    transpose_apply, Matrix.mul_diagonal, conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Compress by a left inverse before applying the mean inequality.
The resulting order bound is then transported back to the output space. -/
theorem gap_lower_matrix (hb : branchRows K P Q V p l) (hm : HasMean P Q s M)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    K * M * Kᴴ ≤ ∑ b, ((p b * exp (s * l b) : ℝ) : ℂ) • vecProj (Vᵀ b) := by
  obtain ⟨⟨L, hl⟩, _, hp, hc, h0, h1⟩ := hb
  have hk : V * (L * K) = K := by
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨y, hy⟩ := hc (Pi.single j 1)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec _ L V, hl, one_mulVec]
  let T : Matrix F F ℂ →ₗ[ℂ] Matrix B B ℂ :=
    { toFun := fun X => (L * K) * X * (L * K)ᴴ
      map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hT (X) (hx : X.PosSemidef) : (T X).PosSemidef :=
    hx.mul_mul_conjTranspose_same (L * K)
  have hd (X : Matrix F F ℂ) (a : B → ℝ)
      (h : K * X * Kᴴ = ∑ b, (a b : ℂ) • vecProj (Vᵀ b)) :
      T X = pairField 1 a := by
    calc
      _ = L * (K * X * Kᴴ) * Lᴴ := by
        change (L * K) * X * (L * K)ᴴ = _
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [h, ← gap_lower_synthesis, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hl,
          Matrix.one_mul, Matrix.mul_assoc, ← conjTranspose_mul, hl, conjTranspose_one,
          Matrix.mul_one]
  let q := fun b => p b * exp (l b)
  have hq (b) : 0 < q b := mul_pos (hp b) (exp_pos _)
  have hn : HasMean (T P) (T Q) s (operatorPath 1 p q s) :=
    ⟨1, p, q, isUnit_one, fun b => (hp b).le, fun b => (hq b).le, hd P p h0, hd Q q h1, rfl⟩
  have h := (hasMean_data T hT hm hn hs).mul_mul_conjTranspose_same V
  have he (b) : edgeSeg (p b) (q b) s = p b * exp (s * l b) := by
    rw [edgeSeg, ite_eq_left ⟨hp b, hq b⟩]
    unfold q
    rw [mul_div_cancel_left₀ _ (hp b).ne', Real.log_exp]
  have ht : V * T M * Vᴴ = K * M * Kᴴ := by
    change V * ((L * K) * M * (L * K)ᴴ) * Vᴴ = _
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hk, Matrix.mul_assoc _ _ Vᴴ,
      ← conjTranspose_mul, hk]
  rw [Matrix.mul_sub, Matrix.sub_mul, ht, operatorPath, funext he, gap_lower_synthesis] at h
  exact sub_nonneg.mp h.nonneg

theorem gap_lower (hb : branchRows K P Q V p l) (hm : HasMean P Q s M)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (K * M * Kᴴ).trace.re ≤ ∑ b, p b * exp (s * l b) := by
  have ht := loewnerLE_trace_re ((loewnerLE_iff_le _ _).mpr (gap_lower_matrix hb hm hs))
  have hv (b) : (vecProj (Vᵀ b)).trace = 1 :=
    (vecProj_isQuantumState (v := Vᵀ b) (hb.2.1 b)).2
  simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hv, mul_one,
    ← Complex.ofReal_sum, Complex.ofReal_re] using ht

end QuantumCommon
