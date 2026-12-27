import AcoStates

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {u v : ℝ}

theorem level_ne (u v : ℝ) : ∃ i, level u v i ≠ 1 := by
  by_contra! h
  have a := h ((false,false),false)
  have b := h ((false,false),true)
  norm_num [level,raw,horiz,height] at a b
  linarith

theorem row_conflict (hu : 0 < u) (hv : 0 < v) (d : Bool) :
    experiment u v d true * experiment u v d false ≠
    experiment u v d false * experiment u v d true := by
  obtain ⟨x,hx⟩ : ∃ x, amp d x ≠ 0 := by
    cases d
    · exact ⟨(false,false),by norm_num [amp,special]⟩
    · exact ⟨special,by simpa [amp] using retain_bounds.1.ne'⟩
  intro eq
  have collapse (r s : Bool) :
      (experiment u v d r * experiment u v d s) (x,false) (x,true) =
      ∑ k : Bool, (experiment u v d r) (x,false) (x,k) * (experiment u v d s) (x,k) (x,true) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    apply sum_eq_single_of_mem x (mem_univ _)
    intro y _ e
    apply sum_eq_zero
    intro k _
    cases r <;> simp [experiment,scaleDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,basic,e.symm]
  have a := Matrix.ext_iff.mpr eq (x,false) (x,true)
  rw [collapse,collapse] at a
  have w : level u v (x,true) = level u v (x,false)/5 := by
    simp [level,raw,height]; ring
  simp only [Fintype.sum_bool, experiment, ↓reduceIte, scaleDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul, basic, of_apply, chip, Bool.false_eq_true,
    w, Complex.ofReal_div, Complex.ofReal_ofNat] at a
  have e : (level u v (x,false) : ℂ)^2 * (amp d x : ℂ) = 0 := by linear_combination (200/3) * a
  exact (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (level_pos hu hv _).ne'))
    (Complex.ofReal_ne_zero.mpr hx)) e

theorem rows_distinct (hu : 0 < u) (hv : 0 < v) (d : Bool) :
    Function.Injective (experiment u v d) := by
  have a : experiment u v d true ≠ experiment u v d false := fun e =>
    row_conflict hu hv d (by rw [e])
  intro i j e
  cases i <;> cases j <;> simp_all

theorem entry_formula (hu : 0 < u) (hv : 0 < v) (d : Bool) (i j : Site) :
    (experiment u v d true) i j =
      ((8 / normSq u v * raw u v i * raw u v j : ℝ) : ℂ) * (basic d) i j := by
  rw [← gain_sq hu hv]
  simp only [experiment,↓reduceIte,scaleDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,level]
  push_cast
  ring

theorem family_cont {z : ℝ × ℝ} (hu : 0 < z.1) (hv : 0 < z.2) (d r : Bool) :
    ContinuousAt (fun a : ℝ × ℝ => experiment a.1 a.2 d r) z := by
  have h (i : Site) : ContinuousAt (fun a : ℝ × ℝ => raw a.1 a.2 i) z := by
    unfold raw horiz
    dsimp only
    split_ifs <;> fun_prop (disch := positivity)
  have p : ContinuousAt (fun a : ℝ × ℝ => normSq a.1 a.2) z :=
    by
      unfold normSq
      exact tendsto_finsetSum _ (fun i _ => (h i).tendsto.pow 2)
  have g : ContinuousAt (fun a : ℝ × ℝ => gain a.1 a.2) z :=
    (continuousAt_const.div p (normSq_pos hu hv).ne').sqrt
  cases r
  · exact continuousAt_const
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [experiment,↓reduceIte,scaleDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,level]
    exact ((Complex.continuous_ofReal.continuousAt.comp (g.mul (h i))).mul
      continuousAt_const).mul (Complex.continuous_ofReal.continuousAt.comp (g.mul (h j)))

end ArithmeticCriticalObstruction

