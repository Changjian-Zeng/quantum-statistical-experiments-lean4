import TraceFamily

noncomputable section
namespace LieMemory
open MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {W G H Y : BoundaryCircle → Space d}
  {A D : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}

def jumpColumn (A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))
    (j : Fin d) : BoundarySpace (Fiber d) :=
  (A - 1) (normalizedColumn A j)

theorem StripPair.jump_columns (h : StripPair W G H a b) (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t)) :
    ∀ᵐ t ∂circleLaw, boundaryColumns (jumpColumn A) t = ((G t - (H t)ᴴ)ᴴ)ᵀ := by
  have eq : ∀ᵐ t ∂circleLaw, ∀ j,
      jumpColumn A j t = onFiber (W t)ᵀ (normalizedColumn A j t) - normalizedColumn A j t := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hA (normalizedColumn A j),
      Lp.coeFn_sub (A (normalizedColumn A j)) (normalizedColumn A j)] with t ht hs
    change (A (normalizedColumn A j) - normalizedColumn A j) t = _
    rw [hs,Pi.sub_apply,ht]
  filter_upwards [eq,h.normalized_columns hw hA,h.boundary] with t he hc ht
  have wh : (W t)ᵀ * (H t)ᵀ = ((G t)ᴴ)ᵀ := by
    rw [← transpose_mul,← ht.2.2,← Matrix.mul_assoc,ht.2.1,Matrix.one_mul]
  rw [conjTranspose_sub,conjTranspose_conjTranspose,transpose_sub,← wh,← hc]
  apply Matrix.ext
  intro i j
  rw [boundaryColumns,Matrix.of_apply,he j]
  rfl

theorem jumpColumn_deriv (D : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) :
    HasDerivAt (fun s : ℝ => jumpColumn (exp (s • D)))
      (fun j => D (circleBase (Fiber d) (unitColumn j))) 0 := by
  let M := fun s : ℝ => exp (s • D)
  have z : (0:ℝ) • D = 0 := zero_smul ℝ D
  have m0 : M 0 = 1 := by simp only [M,z,exp_zero]
  have hm : HasDerivAt M (M 0 * D) 0 := hasDerivAt_exp_smul_const D (0:ℝ)
  rw [m0,one_mul] at hm
  have hd := normalized_path_deriv hm.hasFDerivAt zero_lt_one
    (by rw [m0]; exact column_identity_lower)
  let L := ContinuousLinearMap.restrictScalarsL ℂ (BoundarySpace (Fiber d))
    (BoundarySpace (Fiber d)) ℝ ℝ
  have ha := L.hasFDerivAt.comp_hasDerivAt 0 (hm.sub_const 1)
  apply hasDerivAt_pi.mpr
  intro j
  have a := ha.clm_apply (hasDerivAt_pi.mp hd.hasDerivAt j)
  simp only [Function.comp_apply,m0,sub_self,map_zero,_root_.zero_apply,
    add_zero,normalizedColumn_one] at a
  exact a

theorem jumpColumn_base (hD : ∀ v, ∀ᵐ t ∂circleLaw, D v t = onFiber (Y t)ᵀ (v t)) :
    ∀ᵐ t ∂circleLaw, boundaryColumns
      (fun j => D (circleBase (Fiber d) (unitColumn j))) t = (Y t)ᵀ := by
  have e : ∀ᵐ t ∂circleLaw, ∀ j : Fin d, D (circleBase (Fiber d) (unitColumn j)) t =
      onFiber (Y t)ᵀ (unitColumn j) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hD (circleBase (Fiber d) (unitColumn j)),circle_base_ae (unitColumn j)]
      with t ht hc
    rw [ht,hc]
  filter_upwards [e] with t ht
  apply Matrix.ext
  intro i j
  rw [boundaryColumns,Matrix.of_apply,ht j]
  change ((Y t)ᵀ *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

end LieMemory
