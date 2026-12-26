import BoundaryWeight
import ToeplitzSolve
import FourierConstant

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Matrix Filter
open scoped InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ}
  {W : BoundaryCircle → Space d}

def unitColumn (i : Fin d) : Fiber d := EuclideanSpace.single i 1

def boundaryColumns (f : Fin d → BoundarySpace (Fiber d)) (t : BoundaryCircle) : Space d :=
  Matrix.of fun i j => f j t i

theorem weight_columns (h : CircleWeight W a b) :
    ∃ (A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))
      (f : Fin d → BoundarySpace (Fiber d)),
      (∀ u, ∀ᵐ t ∂circleLaw, A u t = onFiber (W t) (u t)) ∧
      (∀ i, f i - circleBase (Fiber d) (unitColumn i) ∈ strictModes (Fiber d)) ∧
      (∀ i, ∀ z ∈ strictModes (Fiber d), ⟪z,A (f i)⟫_ℂ = 0) := by
  obtain ⟨A,hw,hs,hc⟩ := h.lift
  obtain ⟨R,hr⟩ := toeplitz_solution _ (strict_closed (Fiber d)) A hs h.positive hc
  exact ⟨A,fun i => R (circleBase (Fiber d) (unitColumn i)),hw,fun i => (hr _).1,fun i => (hr _).2⟩

theorem column_inner (v : Fiber d) (i : Fin d) : ⟪unitColumn i,v⟫_ℂ = v i := by
  rw [unitColumn,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem column_pair (f : Fin d → BoundarySpace (Fiber d)) (t : BoundaryCircle)
    (P : Space d) (i j : Fin d) :
    ((boundaryColumns f t)ᴴ * P * boundaryColumns f t) i j = ⟪f i t,onFiber P (f j t)⟫_ℂ := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,fiber_inner]
  rfl

theorem column_dual (f : Fin d → BoundarySpace (Fiber d)) (t : BoundaryCircle)
    (P : Space d) (hp : P.IsHermitian) (i j : Fin d) :
    ((boundaryColumns f t)ᴴ * P) i j = ⟪onFiber P (f i t),unitColumn j⟫_ℂ := by
  rw [fiber_hermitian hp,fiber_inner,Matrix.mul_apply]
  change _ = star (WithLp.ofLp (f i t)) ⬝ᵥ (P *ᵥ Pi.single j 1)
  rw [mulVec_single_one]
  rfl

def CircleAnalytic (R : BoundaryCircle → Space d) : Prop :=
  (∀ i j, Integrable (fun t => R t i j) circleLaw) ∧
  ∀ i j, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * R t i j ∂circleLaw) = 0

variable {f : Fin d → BoundarySpace (Fiber d)}
  {A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}

theorem column_frequency
    (hf : ∀ i, f i - circleBase (Fiber d) (unitColumn i) ∈ strictModes (Fiber d)) :
    CircleAnalytic (boundaryColumns f) := by
  constructor
  · intro i j
    refine (L2.integrable_inner (𝕜 := ℂ) (circleBase _ (unitColumn i)) (f j)).congr ?_
    filter_upwards [circle_base_ae (unitColumn i)] with t ht
    rw [ht,column_inner]
    rfl
  intro i j n hn
  simpa only [column_inner,boundaryColumns,Matrix.of_apply] using affine_moment (hf j) (unitColumn i) n hn

theorem column_origin
    (hf : ∀ i, f i - circleBase (Fiber d) (unitColumn i) ∈ strictModes (Fiber d))
    (i j : Fin d) : (∫ t, boundaryColumns f t i j ∂circleLaw) = (1 : Space d) i j := by
  have h := strict_orthogonal (hf j) (unitColumn i)
  rw [inner_sub_right,sub_eq_zero,L2.inner_def,L2.inner_def] at h
  calc
    _ = ∫ t, ⟪circleBase _ (unitColumn i) t,f j t⟫_ℂ ∂circleLaw := by
      apply integral_congr_ae
      filter_upwards [circle_base_ae (unitColumn i)] with t ht
      rw [ht,column_inner]
      rfl
    _ = _ := h.trans (by
      have hu : (∫ _t : BoundaryCircle, (1 : Space d) i j ∂circleLaw) = (1 : Space d) i j := by simp
      refine Eq.trans ?_ hu
      apply integral_congr_ae
      filter_upwards [circle_base_ae (unitColumn i),circle_base_ae (unitColumn j)] with t hi hj
      rw [hi,hj,column_inner]
      simp [unitColumn,PiLp.single_apply,Matrix.one_apply])

theorem dual_frequency (h : CircleWeight W a b)
    (hw : ∀ u, ∀ᵐ t ∂circleLaw, A u t = onFiber (W t) (u t))
    (ho : ∀ i, ∀ z ∈ strictModes (Fiber d), ⟪z,A (f i)⟫_ℂ = 0) :
    CircleAnalytic (fun t => (boundaryColumns f t)ᴴ * W t) := by
  constructor
  · intro i j
    refine (L2.integrable_inner (𝕜 := ℂ) (A (f i)) (circleBase _ (unitColumn j))).congr ?_
    filter_upwards [circle_base_ae (unitColumn j),hw (f i),h.pos] with t ht hx hp
    rw [ht,hx,column_dual f t _ hp.isHermitian]
  intro i j n hn
  refine Eq.trans (integral_congr_ae ?_) (weighted_dual hw (ho i) (unitColumn j) n hn)
  filter_upwards [h.pos] with t hp
  rw [column_dual f t _ hp.isHermitian]

end LieMemory
