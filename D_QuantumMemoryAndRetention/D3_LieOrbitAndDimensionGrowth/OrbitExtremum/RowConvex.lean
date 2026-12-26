import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace LieMemory
open Matrix NormedSpace Complex.HadamardThreeLines
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

theorem row_contraction (T : Matrix ο ι ℂ) : T * Tᴴ ≤ 1 ↔ ‖T‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_self_mul_conjTranspose T).nonneg,h]
  constructor <;> intro e <;> nlinarith [norm_nonneg T]

theorem row_isometry_left {U : Matrix ο ο ℂ} (hu : U ∈ unitary (Matrix ο ο ℂ))
    (T : Matrix ο ι ℂ) : ‖U * T‖ = ‖T‖ := by
  have e : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hu
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,e,Matrix.one_mul]

theorem row_isometry_right {U : Matrix ι ι ℂ} (hu : U ∈ unitary (Matrix ι ι ℂ))
    (T : Matrix ο ι ℂ) : ‖T * U‖ = ‖T‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,
    row_isometry_left (show Uᴴ ∈ unitary (Matrix ι ι ℂ) from Unitary.star_mem hu),
    Matrix.l2_opNorm_conjTranspose]

theorem row_exp_unitary {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (t : ℝ) :
    exp (((t:ℂ) * Complex.I) • A) ∈ unitary (Matrix ι ι ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change star _ = -_
  rw [star_smul,Matrix.star_eq_conjTranspose,ha.eq,Complex.star_def,map_mul,Complex.conj_I,
    Complex.conj_ofReal,mul_neg,neg_smul]

theorem row_exp_split (A : Matrix ι ι ℂ) (z : ℂ) :
    exp (z • A) = exp (((z.im:ℂ) * Complex.I) • A) * exp ((z.re:ℂ) • A) ∧
    exp (z • A) = exp ((z.re:ℂ) • A) * exp (((z.im:ℂ) * Complex.I) • A) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have e := ((Commute.refl A).smul_left (z.re:ℂ)).smul_right ((z.im:ℂ) * Complex.I)
  have h := exp_add_of_commute e
  rw [← add_smul,Complex.re_add_im] at h
  exact ⟨h.trans e.exp_left.exp_right.eq,h⟩

omit [DecidableEq ο] in
theorem row_product_diff {κ : Type} [Fintype κ] [DecidableEq κ]
    {F : ℂ → Matrix ο ι ℂ} {G : ℂ → Matrix ι κ ℂ}
    (hf : Differentiable ℂ F) (hg : Differentiable ℂ G) :
    Differentiable ℂ (fun z => F z * G z) := by
  let M : (ο → κ → ℂ) →L[ℂ] Matrix ο κ ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h : Differentiable ℂ (fun z i j => (F z * G z) i j) := by
    refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
    simp only [Matrix.mul_apply]
    apply Differentiable.fun_sum
    intro k _
    have a : Differentiable ℂ (fun z => F z i k) :=
      (Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.differentiable.comp hf
    have b : Differentiable ℂ (fun z => G z k j) :=
      (Matrix.entryLinearMap ℂ ℂ k j).toContinuousLinearMap.differentiable.comp hg
    exact a.mul b
  exact M.differentiable.comp h

def rowLine (A : Matrix ι ι ℂ) (B : Matrix ο ο ℂ) (T : Matrix ο ι ℂ) (z : ℂ) :=
  exp (z • B) * T * exp (z • A)

theorem rowLine_norm {A : Matrix ι ι ℂ} {B : Matrix ο ο ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (T : Matrix ο ι ℂ) (z : ℂ) :
    ‖rowLine A B T z‖ = ‖rowLine A B T z.re‖ := by
  unfold rowLine
  rw [(row_exp_split B z).1,(row_exp_split A z).2,Matrix.mul_assoc,Matrix.mul_assoc,
    row_isometry_left (row_exp_unitary hb _),← Matrix.mul_assoc,← Matrix.mul_assoc,
    row_isometry_right (row_exp_unitary ha _)]

theorem rowLine_diff (A : Matrix ι ι ℂ) (B : Matrix ο ο ℂ) (T : Matrix ο ι ℂ) :
    Differentiable ℂ (rowLine A B T) := by
  have h {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℂ) :
      Differentiable ℂ (fun z : ℂ => exp (z • P)) := by
    have e : Differentiable ℂ (exp : Matrix κ κ ℂ → Matrix κ κ ℂ) :=
      fun _ => (exp_analytic _).differentiableAt
    exact e.comp (differentiable_id.smul_const P)
  exact row_product_diff (row_product_diff (h B) (differentiable_const T)) (h A)

theorem rowLine_bound {A : Matrix ι ι ℂ} {B : Matrix ο ο ℂ} {T : Matrix ο ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (h0 : ‖T‖ ≤ 1) (h1 : ‖rowLine A B T 1‖ ≤ 1)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : ‖rowLine A B T z‖ ≤ 1 := by
  have hd := rowLine_diff A B T
  have hc : Continuous (fun t : ℝ => ‖rowLine A B T t‖) :=
    (hd.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  have h : BddAbove ((norm ∘ rowLine A B T) '' verticalClosedStrip 0 1) := by
    refine ⟨m,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [Function.comp_apply,rowLine_norm ha hb]
    exact hm ⟨w.re,hw,rfl⟩
  have l (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {(0:ℝ)}) : ‖rowLine A B T w‖ ≤ 1 := by
    change w.re = 0 at hw
    rw [rowLine_norm ha hb,hw]
    simpa [rowLine] using h0
  have r (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {(1:ℝ)}) : ‖rowLine A B T w‖ ≤ 1 := by
    change w.re = 1 at hw
    rw [rowLine_norm ha hb,hw,Complex.ofReal_one]
    exact h1
  simpa using norm_le_interp_of_mem_verticalClosedStrip₀₁' (rowLine A B T)
    (z := z) hz hd.diffContOnCl h l r

def rowAt (A : Matrix ι ι ℂ) (B : Matrix ο ο ℂ) (T : Matrix ο ι ℂ) (s : ℝ) :=
  exp ((-s/2) • B) * T * exp ((s/2) • A)

theorem row_convex {A : Matrix ι ι ℂ} {B : Matrix ο ο ℂ} {T : Matrix ο ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (h0 : T * Tᴴ ≤ 1)
    (h1 : rowAt A B T 1 * (rowAt A B T 1)ᴴ ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    rowAt A B T s * (rowAt A B T s)ᴴ ≤ 1 := by
  have e (t : ℝ) : rowAt A B T t =
      rowLine ((1/2:ℝ) • A) ((-1/2:ℝ) • B) T t := by
    rw [rowAt,rowLine,Complex.coe_smul,Complex.coe_smul,smul_smul,smul_smul,
      show t * (-1/2) = -t/2 by ring, show t * (1/2) = t/2 by ring]
  rw [row_contraction,e]
  rw [row_contraction,e,Complex.ofReal_one] at h1
  exact rowLine_bound (ha.smul (star_trivial (1/2:ℝ))) (hb.smul (star_trivial (-1/2:ℝ)))
    ((row_contraction _).mp h0) h1 hs

end LieMemory
