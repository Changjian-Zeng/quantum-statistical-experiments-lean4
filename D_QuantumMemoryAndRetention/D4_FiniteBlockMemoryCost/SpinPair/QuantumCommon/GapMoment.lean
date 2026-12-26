import QuantumCommon.CarryTrace

/-! Exact second moments on a subset of linearly independent directions. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {V : Matrix E B ℂ} {L : Matrix B E ℂ} {c : I → B → ℂ}
    {w : I → ℝ} {p : B → ℝ}

/-- Retain only the specified coordinates in a synthesis of vectors.
The columns of the synthesis matrix need not be orthogonal. -/
def momentPart (V : Matrix E B ℂ) (c : I → B → ℂ) (s : Finset B) (i : I) (e : E) : ℂ :=
  ∑ b ∈ s, c i b * V e b

omit [DecidableEq B] in
private theorem moment_image {F : Type} (Q : Matrix F E ℂ)
    (hm : ∑ i, (w i : ℂ) • vecProj (V *ᵥ c i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b)) :
    ∑ i, (w i : ℂ) • vecProj (Q *ᵥ (V *ᵥ c i)) =
      ∑ b, (p b : ℂ) • vecProj (Q *ᵥ (Vᵀ b)) := by
  have h := congrArg (fun M => Q * M * Qᴴ) hm
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    vecProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec] using h

/-- Applying a left inverse to the physical matrix identity yields diagonal
second moments in coordinates, without any assumption on the column norms. -/
theorem moment_coordinates (hl : L * V = 1)
    (hm : ∑ i, (w i : ℂ) • vecProj (V *ᵥ c i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b)) :
    ∑ i, (w i : ℂ) • vecProj (c i) = diagonal (fun b => (p b : ℂ)) := by
  have ht (b : B) : L *ᵥ (Vᵀ b) = Pi.single b 1 := by
    change L *ᵥ (V.col b) = _
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  have h := moment_image L hm
  simp only [ht, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec] at h
  rw [h]
  ext i j
  simp [Matrix.sum_apply, vecProj_apply, Pi.single_apply, Matrix.diagonal_apply]
  split <;> simp_all only

/-- The full matrix identity restricts to each subset by an oblique
projection. The same left inverse works simultaneously for all weights. -/
theorem moment_part_matrix (hl : L * V = 1)
    (hm : ∑ i, (w i : ℂ) • vecProj (V *ᵥ c i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b))
    (s : Finset B) :
    ∑ i, (w i : ℂ) • vecProj (momentPart V c s i) =
      ∑ b ∈ s, (p b : ℂ) • vecProj (Vᵀ b) := by
  let W : Matrix E B ℂ := Matrix.of fun e b => if b ∈ s then V e b else 0
  have hq : W * L * V = W := by rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  have hy (i) : (W * L) *ᵥ (V *ᵥ c i) = momentPart V c s i := by
    rw [Matrix.mulVec_mulVec, hq]
    funext e
    simp [W, Matrix.mulVec, dotProduct, momentPart, mul_comm]
  have hv (b) : (W * L) *ᵥ (Vᵀ b) = if b ∈ s then Vᵀ b else 0 := by
    change (W * L) *ᵥ (V.col b) = _
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hq, Matrix.mulVec_single_one]
    funext e
    by_cases h : b ∈ s <;> simp [W,h,Matrix.col]
  have h := moment_image (W * L) hm
  simp only [hy,hv] at h
  rw [h]
  have hz : vecProj (0 : E → ℂ) = 0 := by ext i j; simp [vecProj_apply]
  simp [apply_ite vecProj, hz, smul_ite]

/-- For unit columns, the weighted squared norms after restricting coordinates
sum to the total weight of the retained columns. -/
theorem moment_part_exact (hl : L * V = 1) (hv : ∀ b, ∑ e, ‖V e b‖ ^ 2 = 1)
    (hm : ∑ i, (w i : ℂ) • vecProj (V *ᵥ c i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b))
    (s : Finset B) :
    ∑ i, w i * (∑ e, ‖momentPart V c s i e‖ ^ 2) = ∑ b ∈ s, p b := by
  have h := congrArg Matrix.trace (moment_part_matrix hl hm s)
  apply Complex.ofReal_injective
  simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, vecProj_trace,
    Matrix.transpose_apply, ← Complex.ofReal_sum, ← Complex.ofReal_mul, hv, mul_one] using h

end QuantumCommon
