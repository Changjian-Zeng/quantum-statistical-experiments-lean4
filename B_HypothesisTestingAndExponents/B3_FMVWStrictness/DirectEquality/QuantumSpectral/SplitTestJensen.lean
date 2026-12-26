import QuantumSpectral.SplitTest

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {J : Type} [Fintype J]

variable {B M X U : Space d} {h : ℝ}

variable {p : ℝ}

/-- Jensen with a possible gap in the total mass, filled by the value zero. -/
theorem split_jensen (hp : 1 ≤ p) (x w : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1) :
    (∑ j, w j * x j) ^ p ≤ ∑ j, w j * (x j ^ p) := by
  let v : Option J → ℝ
    | none => 1 - ∑ j, w j
    | some j => w j
  let y : Option J → ℝ
    | none => 0
    | some j => x j
  have v0 (j : Option J) (_ : j ∈ Finset.univ) : 0 ≤ v j := by
    cases j with
    | none => exact sub_nonneg.mpr hs
    | some i => exact hw i
  have vs : ∑ j, v j = 1 := by rw [Fintype.sum_option]; exact sub_add_cancel _ _
  have y0 (j : Option J) (_ : j ∈ Finset.univ) : y j ∈ Ici (0:ℝ) := by
    cases j with
    | none => exact (le_refl (0:ℝ))
    | some i => exact hx i
  have h := (convexOn_rpow hp).map_sum_le v0 vs y0
  rw [Fintype.sum_option,Fintype.sum_option] at h
  simpa only [v,y,smul_eq_mul,mul_zero,zero_add,Real.zero_rpow (zero_lt_one.trans_le hp).ne'] using h

/-- A doubly substochastic transformation contracts all positive power sums of order at least one. -/
theorem split_substochastic {I : Type} [Fintype I] (hp : 1 ≤ p) (x : J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (w : I → J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ 1) (hc : ∀ j, ∑ i, w i j ≤ 1) :
    ∑ i, (∑ j, w i j * x j) ^ p ≤ ∑ j, x j ^ p := by
  refine (Finset.sum_le_sum (fun i _ => split_jensen hp x (w i) hx (hw i) (hr i))).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (hx j) p) (hc j)

theorem split_basis_diag (V : Space d) (x : Fin d → ℝ) :
    V * diagonal (fun i => (x i : ℂ)) * Vᴴ = ∑ i, x i • basisTest V i := by
  ext j k
  rw [Matrix.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.smul_apply,Complex.real_smul]
  simp only [basisTest,vecMulVec_apply,Pi.star_apply]
  ring

theorem split_basis_bound (X U : Space d) (px : X.PosSemidef) (ub : X ≤ 1)
    (hu : U * Uᴴ = 1) (i : Fin d) : expectation X (basisTest U i) ≤ 1 := by
  have a := (test_order px PosSemidef.one).mp ub (basisTest U i)
    (posSemidef_vecMulVec_self_star _)
  have h : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  rwa [basis_read U 1,Matrix.mul_one,h,Matrix.one_apply_eq,Complex.one_re] at a

/-- The transition kernel induced by a contraction between two bases. -/
def splitKernel (D U V : Space d) (i j : Fin d) :=
  expectation (basisTest V j) (Dᴴ * basisTest U i * D)

theorem split_kernel_row {D V : Space d} (hD : D * Dᴴ ≤ 1)
    (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1) (i : Fin d) :
    ∑ j, splitKernel D U V i j ≤ 1 := by
  unfold splitKernel expectation
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,basis_sum V hv,Matrix.one_mul,
    trace_mul_cycle]
  exact split_basis_bound _ _ (posSemidef_self_mul_conjTranspose D) hD hu i

theorem split_kernel_col {D V : Space d} (hD : Dᴴ * D ≤ 1)
    (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1) (j : Fin d) :
    ∑ i, splitKernel D U V i j ≤ 1 := by
  unfold splitKernel expectation
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.mul_sum,basis_sum U hu,Matrix.mul_one,trace_mul_comm]
  exact split_basis_bound _ _ (posSemidef_conjTranspose_mul_self D) hD hv j

theorem split_kernel_pos (D U V : Space d) (i j : Fin d) :
    0 ≤ splitKernel D U V i j := by
  have a : (basisTest U i).PosSemidef := posSemidef_vecMulVec_self_star _
  exact expectation_positive (show (basisTest V j).PosSemidef from posSemidef_vecMulVec_self_star _)
    (a.conjTranspose_mul_mul_same D)

theorem split_kernel_mix (D U V : Space d) (x : Fin d → ℝ) (i : Fin d) :
    expectation (D * (V * diagonal (fun j => (x j : ℂ)) * Vᴴ) * Dᴴ) (basisTest U i) =
    ∑ j, splitKernel D U V i j * x j := by
  rw [split_basis_diag]
  have e (X T : Space d) : expectation (D * X * Dᴴ) T = expectation X (Dᴴ * T * D) := by
    unfold expectation
    rw [Matrix.mul_assoc D X,Matrix.mul_assoc D,trace_mul_comm D]
    simp only [Matrix.mul_assoc]
  rw [e,expectation_weighted]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end QuantumSpectral
