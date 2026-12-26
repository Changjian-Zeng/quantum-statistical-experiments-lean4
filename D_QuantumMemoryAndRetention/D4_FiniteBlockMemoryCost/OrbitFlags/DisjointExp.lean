import ExpLine

noncomputable section
namespace LieMemory
open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exp_annihilator {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {P Q : R} (h : P * Q = 0) : exp P * Q = Q := by
  rw [← ((exp_series_hasSum_exp' (𝕂 := ℝ) P).mul_right Q).tsum_eq]
  rw [tsum_eq_single 0]
  · simp
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => rw [smul_mul_assoc,pow_succ,mul_assoc,h,mul_zero,smul_zero]

theorem disjoint_exp_direction {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (A : E →L[ℝ] R) (x y : E) (hx : A x * A y = 0) (hy : A y * A x = 0) :
    fderiv ℝ (fun z => exp (A z)) x y = A y := by
  have c : Commute (A x) (A y) := hx.trans hy.symm
  have hd : DifferentiableAt ℝ (fun z => exp (A z)) x :=
    (exp_analytic (𝕂 := ℝ) (A x)).differentiableAt.comp x A.differentiableAt
  have line : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have dl := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have ds := (hasDerivAt_exp_smul_const (A y) (0:ℝ)).const_mul (exp (A x))
  rw [zero_smul,exp_zero,one_mul,exp_annihilator hx] at ds
  apply dl.unique
  refine ds.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change exp (A (x + s • y)) = exp (A x) * exp (s • A y)
  rw [map_add,map_smul,site_exp_sum (c.smul_right s)]

theorem disjoint_signed {D Y : ℝ → Space d}
    (h : ∀ u, Y u = 0 ∨ D u = 0) (t : BoundaryCircle) :
    signedData Y t = 0 ∨ signedData D t = 0 := by
  rcases h (boundaryHeight (fourier 1 t)) with e | e
  · exact Or.inl (by simp only [signedData,e,neg_zero,ite_self])
  · exact Or.inr (by simp only [signedData,e,neg_zero,ite_self])

theorem disjoint_operator_mul
    {P Q : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)} {D Y : ℝ → Space d}
    (hx : ∀ v, ∀ᵐ t ∂circleLaw, P v t = onFiber (signedData D t)ᵀ (v t))
    (hy : ∀ v, ∀ᵐ t ∂circleLaw, Q v t = onFiber (signedData Y t)ᵀ (v t))
    (h : ∀ u, Y u = 0 ∨ D u = 0) : P * Q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change P (Q v) = (0 : BoundarySpace (Fiber d))
  apply Lp.ext
  filter_upwards [hx (Q v),hy v,Lp.coeFn_zero (Fiber d) 2 circleLaw] with t hp hq hz
  rw [hp,hq,hz]
  rcases disjoint_signed h t with he | he
  · rw [he,Matrix.transpose_zero,show onFiber (0:Space d) = 0 from map_zero _]
    simp
  · rw [he,Matrix.transpose_zero,show onFiber (0:Space d) = 0 from map_zero _]
    rfl

theorem disjoint_exp_deriv
    (A : E →L[ℝ] (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)))
    (x y : E) {D Y : ℝ → Space d}
    (hx : ∀ v, ∀ᵐ t ∂circleLaw, A x v t = onFiber (signedData D t)ᵀ (v t))
    (hy : ∀ v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (signedData Y t)ᵀ (v t))
    (h : ∀ u, Y u = 0 ∨ D u = 0) :
    fderiv ℝ (fun z => exp (A z)) x y = A y :=
  disjoint_exp_direction A x y (disjoint_operator_mul hx hy h)
    (disjoint_operator_mul hy hx fun u => (h u).symm)

end LieMemory
