import LineFamilies

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped InnerProductSpace ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {a b : ℝ} {W G H : BoundaryCircle → Space d}
  {A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}

def normalizedColumn (A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))
    (j : Fin d) : BoundarySpace (Fiber d) := by
  letI : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  exact toeplitzMap (strictModes (Fiber d)) A (circleBase (Fiber d) (unitColumn j))

def inverseColumn (H : BoundaryCircle → Space d) (j : Fin d) (t : BoundaryCircle) : Fiber d :=
  WithLp.toLp 2 (fun i => H t i j)

theorem normalized_expansion (v : Fiber d) : ∑ i, v i • unitColumn i = v := by
  ext j
  rw [← column_inner _ j, inner_sum]
  simp only [inner_smul_right,column_inner]
  simp [unitColumn,PiLp.single_apply]

theorem normalized_component (z : BoundarySpace (Fiber d)) (i : Fin d) :
    MemLp (fun t => z t i) 2 circleLaw := by
  simpa only [innerSL_apply_apply,column_inner] using
    (Lp.memLp z).continuousLinearMap_comp (innerSL ℂ (unitColumn i))

theorem CircleFactor.inverse_memLp (h : CircleFactor W G H a b) (j : Fin d) :
    MemLp (inverseColumn H j) 2 circleLaw := by
  have u (i : Fin d) : MemLp (fun t => H t i j) 2 circleLaw :=
    MemLp.of_bound (h.backward.1 i j).aestronglyMeasurable _ (h.inverseBound i j)
  have e : inverseColumn H j = (fun t => ∑ i, H t i j • unitColumn i) :=
    funext fun t => (normalized_expansion (inverseColumn H j t)).symm
  rw [e]
  exact memLp_finsetSum _ (f := fun i t => H t i j • unitColumn i)
    (fun i _ => (u i).smul (memLp_top_const _))

theorem normalized_mode {z : BoundarySpace (Fiber d)} (n : ℤ) (i : Fin d) :
    ⟪circleBase _ (unitColumn i),boundaryShift n z⟫_ℂ =
      ∫ t, fourier n t * z t i ∂circleLaw := by
  rw [shift_integral]
  apply integral_congr_ae
  filter_upwards [circle_base_ae (unitColumn i)] with t ht
  rw [ht,column_inner]

theorem normalized_strict {z : BoundarySpace (Fiber d)}
    (hz : z ∈ strictModes (Fiber d)) (i : Fin d) (n : ℤ) (hn : 0 ≤ n) :
    (∫ t, fourier n t * z t i ∂circleLaw) = 0 := by
  rw [← normalized_mode]
  exact hz _ hn _

theorem normalized_affine (hh : CircleAnalytic H)
    (mean : ∀ i j, (∫ t, H t i j ∂circleLaw) = (1 : Space d) i j)
    (j : Fin d) (z : BoundarySpace (Fiber d)) (hz : (⇑z) =ᵐ[circleLaw] inverseColumn H j) :
    z - circleBase (Fiber d) (unitColumn j) ∈ strictModes (Fiber d) := by
  intro n hn v
  have eq (i : Fin d) :
      ⟪circleBase _ (unitColumn i),boundaryShift n (z - circleBase _ (unitColumn j))⟫_ℂ = 0 := by
    rw [map_sub,inner_sub_right,sub_eq_zero,normalized_mode]
    have e : (∫ t, fourier n t * z t i ∂circleLaw) = ∫ t, fourier n t * H t i j ∂circleLaw := by
      apply integral_congr_ae
      filter_upwards [hz] with t ht
      rw [ht]
      rfl
    rw [e]
    rcases hn.eq_or_lt with h | h
    · subst n
      simp only [fourier_zero,one_mul,mean,shift_zero,L2.inner_def]
      have c : (∫ _t : BoundaryCircle, (1 : Space d) i j ∂circleLaw) = (1 : Space d) i j := by simp
      refine c.symm.trans (integral_congr_ae ?_)
      filter_upwards [circle_base_ae (unitColumn i),circle_base_ae (unitColumn j)] with t hi hj
      rw [hi,hj,column_inner]
      simp [unitColumn,PiLp.single_apply,Matrix.one_apply]
    · rw [hh.2 i j n h,strict_orthogonal (positive_base _ h)]
  rw [← normalized_expansion v,map_sum,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,inner_smul_left,eq,mul_zero]

theorem CircleFactor.inverse_inner (h : CircleFactor W G H a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t) (v t))
    (j : Fin d) (v : BoundarySpace (Fiber d)) (hv : (⇑v) =ᵐ[circleLaw] inverseColumn H j)
    (z : BoundarySpace (Fiber d)) :
    ∀ᵐ t ∂circleLaw, ⟪A v t,z t⟫_ℂ = ∑ i, G t j i * z t i := by
  filter_upwards [hA v,hv,h.unit,h.weight] with t hA' hv' hu hw
  have e (i) : A v t i = conj (G t j i) := by
    rw [hA',hv']
    change (W t * H t) i j = _
    rw [← hw,Matrix.mul_assoc,hu.1,Matrix.mul_one]
    rfl
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [RCLike.inner_apply',e,starRingEnd_self_apply])

theorem CircleFactor.inverse_orthogonal (h : CircleFactor W G H a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t) (v t))
    (j : Fin d) (v : BoundarySpace (Fiber d)) (hv : (⇑v) =ᵐ[circleLaw] inverseColumn H j)
    (z : BoundarySpace (Fiber d)) (hz : z ∈ strictModes (Fiber d)) :
    ⟪z,A v⟫_ℂ = 0 := by
  have hg (i : Fin d) : MemLp (fun t => G t j i) 2 circleLaw :=
    MemLp.of_bound (h.forward.1 j i).aestronglyMeasurable _ (h.bounded j i)
  have hi (i : Fin d) : Integrable (fun t => G t j i * z t i) circleLaw :=
    (hg i).integrable_mul (normalized_component z i)
  have e (i : Fin d) : (∫ t, G t j i * z t i ∂circleLaw) = 0 := by
    have c := conv_coeff (hg i) (normalized_component z i) (h.forward.2 j i)
      (fun n hn => normalized_strict hz i n hn.le) 0
    have h0 := normalized_strict hz i 0 le_rfl
    simp only [fourier_zero,one_mul] at h0
    simpa only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,Nat.sub_zero,
      fourierCoeff,neg_zero,fourier_zero,one_smul,h0,mul_zero] using c
  rw [← inner_conj_symm,L2.inner_def,integral_congr_ae (h.inverse_inner hA j v hv z),
    integral_finsetSum _ (fun i _ => hi i),Finset.sum_eq_zero (fun i _ => e i),map_zero]

theorem CircleFactor.normalized_solution (h : CircleFactor W G H a b)
    (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t) (v t))
    (mean : ∀ i j, (∫ t, H t i j ∂circleLaw) = (1 : Space d) i j)
    (j : Fin d) : (h.inverse_memLp j).toLp _ = normalizedColumn A j := by
  have : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  have lo := field_lower hA (hw.lower.mono fun _ ht => fiber_lower ht)
  have e := (h.inverse_memLp j).coeFn_toLp
  exact toeplitz_unique (strictModes (Fiber d)) A hw.positive lo _ _
    (normalized_affine h.backward mean j _ e) (h.inverse_orthogonal hA j _ e)

theorem StripPair.normalized_column (h : StripPair W G H a b)
    (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t))
    (j : Fin d) : (h.transposed.inverse_memLp j).toLp _ = normalizedColumn A j := by
  apply h.transposed.normalized_solution hw.transpose hA
  intro i k
  have e := h.origin.2
  rw [stripMatrix,stripCoordinate_zero] at e
  have v := congrArg (fun X : Space d => X k i) e
  simpa only [diskMatrix,Matrix.of_apply,diskSeries_zero,transpose_apply,Matrix.one_apply,
    eq_comm] using v

theorem StripPair.normalized_columns (h : StripPair W G H a b)
    (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t)) :
    ∀ᵐ t ∂circleLaw, boundaryColumns (normalizedColumn A) t = (H t)ᵀ := by
  have e : ∀ᵐ t ∂circleLaw, ∀ j, normalizedColumn A j t =
      inverseColumn (fun u => (H u)ᵀ) j t := by
    apply ae_all_iff.mpr
    intro j
    rw [← h.normalized_column hw hA j]
    exact (h.transposed.inverse_memLp j).coeFn_toLp
  filter_upwards [e] with t ht
  ext i j
  rw [boundaryColumns,Matrix.of_apply,ht j]
  rfl

end LieMemory
