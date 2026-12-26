import QuantumCommon.OrderLoss
import QuantumCommon.MeanBlockDiag
import QuantumCommon.MeanData

/-! Shorting to a line need not commute with taking a geometric midpoint. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

/-- Both endpoints have the same shorted coordinate K. The midpoint
has a different shorted coordinate L, even though the endpoints commute. -/
def distinctMidCuts (J : Matrix (Fin 2) (Fin 1) ℂ)
    (A B M : Matrix (Fin 2) (Fin 2) ℂ) (K L : Matrix (Fin 1) (Fin 1) ℂ) : Prop :=
  A.PosDef ∧ B.PosDef ∧ M.PosDef ∧ A * B = B * A ∧ HasMean A B (1/2) M ∧
  (∀ P, J * P * Jᴴ ≤ A ↔ P ≤ K) ∧
  (∀ P, J * P * Jᴴ ≤ B ↔ P ≤ K) ∧
  (∀ P, J * P * Jᴴ ≤ M ↔ P ≤ L) ∧
  HasMean K K (1/2) K ∧ K 0 0 ≠ L 0 0 ∧ ¬ HasMean K K (1/2) L

private theorem example_endpoint_mean :
    HasMean (diagonal ![1,9] : Matrix (Fin 2) (Fin 2) ℂ)
      (diagonal ![9,1]) (1/2) (diagonal ![3,3]) := by
  let a : Fin 2 → ℝ := ![1,9]
  let b : Fin 2 → ℝ := ![9,1]
  have ha (i) : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  have hb (i) : 0 ≤ b i := by fin_cases i <;> norm_num [b]
  refine ⟨1, a, b, isUnit_one, ha, hb, ?_, ?_, ?_⟩
  · simp only [pairField, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [a]
  · simp only [pairField, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [b]
  · simp only [operatorPath, pairField, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    congr 1
    funext i
    rw [mean_block_half (ha i) (hb i)]
    have h9 : Real.sqrt 9 = 3 := by rw [show (9:ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]
    fin_cases i <;> norm_num [a,b,h9]

private theorem example_scalar_mean (u : ℝ) (hu : 0 < u) :
    let K : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ => (u:ℂ))
    HasMean K K (1/2) K := by
  refine ⟨1, fun _ => u, fun _ => u, isUnit_one, fun _ => hu.le, fun _ => hu.le,
    by simp [pairField], by simp [pairField], ?_⟩
  simp [operatorPath, pairField, edgeSeg, hu, hu.ne']

private theorem example_short_order {t x y u : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (he : (t * (t/x) + t * (t/y)) * u = 1) :
    let J : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ => (t:ℂ)
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(x:ℂ),(y:ℂ)]
    ∀ P, J * P * Jᴴ ≤ D ↔ P ≤ diagonal (fun _ => (u:ℂ)) := by
  intro J D P
  let F : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ => (![(t/x:ℝ),(t/y:ℝ)] i : ℂ)
  have hd : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> simp [Complex.pos_iff, hx, hy]
  have hf : D * F = J := by
    ext i j
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    fin_cases i <;> simp [D, F, J, diagonal_mul] <;> field_simp
  have hi (f) (h : J *ᵥ f = 0) : f = 0 := by
    have h' := congrFun h 0
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    funext i
    fin_cases i
    simpa [J, mulVec, dotProduct, ht'] using h'
  rw [shorted_order_iff hd.posSemidef hf hi]
  suffices (Jᴴ * F)⁻¹ = diagonal (fun _ => (u:ℂ)) by rw [this]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  rw [mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have hh := congrArg Complex.ofReal he
  simpa [J, F, Matrix.one_apply] using hh

theorem steady_short_example {t : ℝ} (ht : 0 < t) :
    distinctMidCuts (Matrix.of fun _ _ => (t:ℂ)) (diagonal ![1,9]) (diagonal ![9,1])
      (diagonal ![3,3]) (diagonal fun _ => ((9/(10*t^2) : ℝ) : ℂ))
      (diagonal fun _ => ((3/(2*t^2) : ℝ) : ℂ)) := by
  have hne : (diagonal (fun _ : Fin 1 => ((9/(10*t^2) : ℝ) : ℂ))) 0 0 ≠
      (diagonal (fun _ : Fin 1 => ((3/(2*t^2) : ℝ) : ℂ))) 0 0 := by
    rw [diagonal_apply_eq, diagonal_apply_eq, Ne, Complex.ofReal_inj]
    intro h
    field_simp at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, example_endpoint_mean, ?_, ?_, ?_,
    example_scalar_mean _ (by positivity), hne, ?_⟩
  · apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.pos_iff]
  · apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.pos_iff]
  · apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.pos_iff]
  · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · simpa only [Complex.ofReal_one,Complex.ofReal_ofNat] using
      example_short_order ht (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<9)
        (u := 9/(10*t^2)) (by field_simp; ring)
  · simpa only [Complex.ofReal_one,Complex.ofReal_ofNat] using
      example_short_order ht (by norm_num : (0:ℝ)<9) (by norm_num : (0:ℝ)<1)
        (u := 9/(10*t^2)) (by field_simp; ring)
  · simpa only [Complex.ofReal_ofNat] using
      example_short_order ht (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<3)
        (u := 3/(2*t^2)) (by field_simp; ring)
  · intro h
    have g := example_scalar_mean (9/(10*t^2)) (by positivity)
    have hs : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have hl := hasMean_data (LinearMap.id (R := ℂ)) (fun _ hx => hx) g h hs
    have hr := hasMean_data (LinearMap.id (R := ℂ)) (fun _ hx => hx) h g hs
    have he := le_antisymm (sub_nonneg.mp hl.nonneg) (sub_nonneg.mp hr.nonneg)
    exact hne (congrArg (fun M => M 0 0) he)

theorem steady_short_line :
    distinctMidCuts (Matrix.of fun _ _ => (1:ℂ)) (diagonal ![1,9]) (diagonal ![9,1])
      (diagonal ![3,3]) (diagonal fun _ => (9/10:ℂ))
      (diagonal fun _ => (3/2:ℂ)) := by
  simpa using steady_short_example (by norm_num : (0:ℝ) < 1)

theorem steady_short_isometry :
    let J : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ => (Real.sqrt (1/2):ℂ)
    Jᴴ * J = 1 ∧
    distinctMidCuts J (diagonal ![1,9]) (diagonal ![9,1]) (diagonal ![3,3])
      (diagonal fun _ => (9/5:ℂ)) (diagonal fun _ => (3:ℂ)) := by
  intro J
  have h : (Real.sqrt (1/2))^2 = 1/2 := Real.sq_sqrt (by norm_num)
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h' := congrArg Complex.ofReal h
    push_cast at h'
    simp only [J, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.one_apply, ite_true]
    linear_combination 2*h'
  · have he := steady_short_example (t := Real.sqrt (1/2)) (by positivity)
    rw [h] at he
    norm_num [J] at he ⊢
    exact he

end QuantumCommon
