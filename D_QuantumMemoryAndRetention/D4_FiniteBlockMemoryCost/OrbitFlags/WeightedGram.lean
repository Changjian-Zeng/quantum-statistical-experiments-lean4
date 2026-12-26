import CircleColumns
noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {a b : ℝ}
  {W R : BoundaryCircle → Space d} {M : Space d}

theorem full_mean (hr : CircleAnalytic R)
    (he : ∀ i j, (∫ t, R t i j ∂circleLaw) = (1 : Space d) i j)
    (v : Fin d → ℂ) (i : Fin d) :
    (∫ t, (R t *ᵥ v) i ∂circleLaw) = v i := by
  change (∫ t, ∑ k, R t i k * v k ∂circleLaw) = v i
  rw [integral_finsetSum _ (fun k _ => (hr.1 i k).mul_const (v k))]
  simp_rw [integral_mul_const,he]
  exact congrFun (one_mulVec v) i

theorem gram_definite (h : CircleWeight W a b) (hr : CircleAnalytic R)
    (he : ∀ i j, (∫ t, R t i j ∂circleLaw) = (1 : Space d) i j)
    (hm : ∀ᵐ t ∂circleLaw, (R t)ᴴ * W t * R t = M) : M.PosDef := by
  obtain ⟨x,hx,hp⟩ := (hm.and h.pos).exists
  refine PosDef.of_dotProduct_mulVec_pos (hx ▸ hp.posSemidef.conjTranspose_mul_mul_same (R x)
    |>.isHermitian) ?_
  intro v hv
  by_contra hn
  have hz : ∀ᵐ t ∂circleLaw, R t *ᵥ v = 0 := by
    filter_upwards [hm,h.pos] with t ht hw
    by_contra hc
    apply hn
    rw [← ht, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← Matrix.star_mulVec,
      ← mulVec_mulVec]
    exact hw.dotProduct_mulVec_pos hc
  apply hv
  funext i
  rw [← full_mean hr he v i]
  calc
    _ = ∫ _t : BoundaryCircle, (0:ℂ) ∂circleLaw := by
      apply integral_congr_ae
      filter_upwards [hz] with t ht
      rw [ht]
      rfl
    _ = _ := by simp

theorem gram_construction (h : CircleWeight W a b) :
    ∃ (R : BoundaryCircle → Space d) (M : Space d),
      CircleAnalytic R ∧ CircleAnalytic (fun t => (R t)ᴴ * W t) ∧
      (∀ i j, (∫ t, R t i j ∂circleLaw) = (1 : Space d) i j) ∧
      M.PosDef ∧ (∀ᵐ t ∂circleLaw, (R t)ᴴ * W t * R t = M) := by
  obtain ⟨A,f,hw,hf,ho⟩ := weight_columns h
  let R := boundaryColumns f
  let F := fun t => (R t)ᴴ * W t * R t
  have hh (i j) : (fun t => F t i j) =ᵐ[circleLaw]
      (fun t => ⟪onFiber (W t) (f i t),f j t⟫_ℂ) := by
    filter_upwards [h.pos] with t ht
    exact (column_pair f t (W t) i j).trans (fiber_hermitian ht.isHermitian _ _).symm
  have hi (i j) : Integrable (fun t => F t i j) circleLaw :=
    (weighted_integrable hw (f i) (f j)).congr (hh i j).symm
  have hs : ∀ᵐ t ∂circleLaw, (F t).IsHermitian :=
    h.pos.mono fun t ht => (ht.posSemidef.conjTranspose_mul_mul_same (R t)).isHermitian
  have hz (i j) (n : ℤ) (hn : 0 < n) : (∫ t, fourier n t * F t i j ∂circleLaw) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (weighted_positive hw (hf j) (ho i) n hn)
    filter_upwards [hh i j] with t ht
    rw [ht]
  let M := Matrix.of fun i j => ∫ t, F t i j ∂circleLaw
  have hm : ∀ᵐ t ∂circleLaw, (R t)ᴴ * W t * R t = M := hermitian_fourier_constant hi hs hz
  exact ⟨R,M,column_frequency hf,dual_frequency h hw ho,column_origin hf,
    gram_definite h (column_frequency hf) (column_origin hf) hm,hm⟩

end LieMemory
