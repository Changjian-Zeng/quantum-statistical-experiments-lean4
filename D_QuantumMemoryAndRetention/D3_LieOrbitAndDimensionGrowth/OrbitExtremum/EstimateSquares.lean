import RationalIntegral

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def evaluation (A X : Matrix ι ι ℂ) := (A * X).trace.re

def linearEstimate (N : α → Matrix ι ι ℂ) (r : α → ℝ) : Matrix ι ι ℂ :=
  ∑ k, r k • N k

variable {N : α → Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem estimate_hermitian (hn : ∀ i, 0 ≤ N i) (r : α → ℝ) :
    (linearEstimate N r).IsHermitian := by
  change (linearEstimate N r)ᴴ = _
  rw [linearEstimate,conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_smul,star_trivial,(Matrix.nonneg_iff_posSemidef.mp (hn i)).isHermitian.eq]

theorem estimate_square (hn : ∀ i, 0 ≤ N i) (h1 : ∑ i, N i = 1) (r : α → ℝ) :
    linearEstimate N r * linearEstimate N r ≤ linearEstimate N (fun i => r i ^ 2) := by
  let X := linearEstimate N r
  have hx : Xᴴ = X := (estimate_hermitian hn r).eq
  have h (i : α) :
      0 ≤ (r i)^2 • N i - X * (r i • N i) - (r i • N i) * X + X * N i * X := by
    have a := Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp (hn i)).mul_mul_conjTranspose_same
        (r i • (1 : Matrix ι ι ℂ) - X))
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hx,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,
      Matrix.sub_mul,smul_smul,← pow_two] at a
    rw [← Matrix.mul_smul X,sub_sub_eq_add_sub] at a
    rw [sub_add_eq_add_sub]
    exact a
  have b := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Matrix.mul_sum,← Matrix.sum_mul,← Matrix.sum_mul,← Matrix.mul_sum,h1,
    Matrix.mul_one] at b
  change 0 ≤ linearEstimate N (fun i => r i ^ 2) - X*X - X*X + X*X at b
  rw [sub_add_cancel,sub_nonneg] at b
  exact b

omit [DecidableEq ι] in
theorem estimate_trace (A : Matrix ι ι ℂ) (N : α → Matrix ι ι ℂ) (r : α → ℝ) :
    evaluation A (linearEstimate N r) = ∑ i, r i * evaluation A (N i) := by
  simp [evaluation,linearEstimate,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,
    Matrix.mul_smul,trace_smul]

theorem estimate_second {A : Matrix ι ι ℂ} (ha : 0 ≤ A)
    (hn : ∀ i, 0 ≤ N i) (h1 : ∑ i, N i = 1) (r : α → ℝ) :
    evaluation A (linearEstimate N r * linearEstimate N r) ≤
      ∑ i, r i^2 * evaluation A (N i) := by
  have h := pair_mono (estimate_square hn h1 r) ha
  rw [trace_mul_comm _ A, trace_mul_comm _ A] at h
  rw [← estimate_trace _ _ (fun i => r i^2)]
  exact h

def quadraticValue (A B X : Matrix ι ι ℂ) (t : ℝ) :=
  2 * evaluation A X - t * evaluation A (X*X) - (1-t) * evaluation B (X*X)

theorem estimate_lower {A B : Matrix ι ι ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hn : ∀ i, 0 ≤ N i) (h1 : ∑ i, N i = 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ X : Matrix ι ι ℂ, X.IsHermitian ∧
      ∑ i, fraction (evaluation A (N i)) (evaluation B (N i)) t ≤ quadraticValue A B X t := by
  let P := fun i => evaluation A (N i)
  let Q := fun i => evaluation B (N i)
  let r := fun i => P i / mixture (P i) (Q i) t
  refine ⟨linearEstimate N r,estimate_hermitian hn r,?_⟩
  have b : ∑ i, fraction (P i) (Q i) t =
      2 * ∑ i, r i * P i - t * ∑ i, r i^2 * P i - (1-t) * ∑ i, r i^2 * Q i := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : fraction (P i) (Q i) t =
        2 * (r i * P i) - (r i)^2 * mixture (P i) (Q i) t := by
      unfold fraction r
      by_cases e : mixture (P i) (Q i) t = 0
      · simp [e]
      field_simp
      ring
    rw [h]
    unfold mixture
    ring
  unfold quadraticValue
  rw [estimate_trace]
  refine b.trans_le ?_
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (estimate_second ha hn h1 r) ht.1.le)) (mul_le_mul_of_nonneg_left
    (estimate_second hb hn h1 r) (sub_nonneg.mpr ht.2.le))

end LieMemory
