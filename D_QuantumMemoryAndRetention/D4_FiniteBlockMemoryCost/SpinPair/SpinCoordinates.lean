import SpinGrouped
import QuantumCommon.SpinPairDecision

noncomputable section
namespace SpinGrouped
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 550000

abbrev Space (G : Type) := EuclideanSpace ℂ G
variable {G H D : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype D]

def coordinates (K : Space G →L[ℂ] Space H) : Matrix H G ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun G ℂ).toBasis
    (EuclideanSpace.basisFun H ℂ).toBasis K.toLinearMap

theorem coordinates_rank (K : Space G →L[ℂ] Space H) :
    (coordinates K).rank = finrank ℂ (LinearMap.range K.toLinearMap) := by
  rw [rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun H ℂ).toBasis
    (EuclideanSpace.basisFun G ℂ).toBasis,coordinates,toLin_toMatrix]

theorem coordinates_comp {F : Type} [Fintype F] [DecidableEq F]
    (A : Space H →L[ℂ] Space F) (B : Space G →L[ℂ] Space H) :
    coordinates (A.comp B) = coordinates A * coordinates B :=
  LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun H ℂ).toBasis _ _ _

theorem coordinates_adjoint (K : Space G →L[ℂ] Space H) :
    coordinates (adjoint K) = (coordinates K)ᴴ := by
  unfold coordinates
  rw [← adjoint_toLinearMap,LinearMap.toMatrix_adjoint]

theorem coordinates_sum (K : D → Space G →L[ℂ] Space H) :
    coordinates (∑ d, K d) = ∑ d, coordinates (K d) := by
  unfold coordinates
  rw [toLinearMap_sum,map_sum]

abbrev operator (G : Type) [Fintype G] [DecidableEq G] :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G)

theorem coordinates_square (X : Space G →L[ℂ] Space G) :
    coordinates X = (operator G).symm X := rfl

theorem coordinates_state {X : Matrix G G ℂ} (h : IsQuantumState X) :
    0 ≤ (operator G) X ∧
    LinearMap.trace ℂ (Space G) ((operator G) X).toLinearMap = 1 := by
  constructor
  · rw [← map_zero (operator G)]
    exact OrderHomClass.mono (operator G) h.1.nonneg
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun G ℂ).toBasis]
  change (coordinates (operator G X)).trace = 1
  rw [coordinates_square,StarAlgEquiv.symm_apply_apply,h.2]

theorem coordinates_channel {k : ℕ} (K : D → Space G →L[ℂ] Space H)
    (rk : ∀ d, finrank ℂ (LinearMap.range (K d).toLinearMap) ≤ k)
    (tp : ∑ d, (adjoint (K d)).comp (K d) = 1) :
    ∃ Φ : CPTPMap G H, (∀ d, (Φ.kraus d).rank ≤ k) ∧
      ∀ S, Φ.apply (coordinates S) = coordinates (PairedTransfer.send K S) := by
  let e := (Fintype.equivFin D).symm
  have eq : ∑ d, (coordinates (K d))ᴴ * coordinates (K d) = 1 := by
    have h := congrArg coordinates tp
    rw [coordinates_sum, coordinates_square (1 : Space G →L[ℂ] Space G),map_one] at h
    simpa only [coordinates_comp,coordinates_adjoint] using h
  let Φ : CPTPMap G H := ⟨⟨Fintype.card D,fun i => coordinates (K (e i))⟩,
    (e.sum_comp (fun d => (coordinates (K d))ᴴ * coordinates (K d))).trans eq⟩
  refine ⟨Φ,fun i => (coordinates_rank (K (e i))).trans_le (rk (e i)),fun S => ?_⟩
  change ∑ i, coordinates (K (e i)) * coordinates S * (coordinates (K (e i)))ᴴ =
    coordinates (∑ d, ((K d).comp S).comp (adjoint (K d)))
  simp only [coordinates_sum,coordinates_comp,coordinates_adjoint]
  exact e.sum_comp (fun d => coordinates (K d) * coordinates S * (coordinates (K d))ᴴ)

theorem coordinates_tail (Φ : CPTPMap G H)
    {X : Matrix G G ℂ} {Y : Matrix H H ℂ} {δ t : ℝ}
    (hx : IsQuantumState X) (hy : IsQuantumState Y)
    {S : Space G →L[ℂ] Space G} (le : S ≤ (operator G) X)
    (out : Φ.apply (coordinates S) = (t : ℂ) • Y)
    (ht : t ≤ 1) (he : 1-t ≤ δ) :
    spinNear (Φ.apply X) Y δ := by
  have hr : coordinates S ≤ X := by
    rw [coordinates_square]
    have a := OrderHomClass.mono (operator G).symm le
    rwa [StarAlgEquiv.symm_apply_apply] at a
  have pos := Φ.apply_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hr))
  have ht' : (Φ.apply X).trace.re = Y.trace.re := by rw [Φ.apply_trace,hx.2,hy.2]
  have hm := (Φ.apply_posSemidef hx.1).isHermitian.sub hy.1.isHermitian
  refine ⟨ht',hm,spin_half_of_part _ _ hm ht' ⟨_,pos,?_,?_⟩⟩
  · rw [Φ.apply_sub,out,trace_sub,trace_smul,Φ.apply_trace,hx.2,hy.2,smul_eq_mul,mul_one,
      Complex.sub_re,Complex.one_re,Complex.ofReal_re]
    exact he
  · have h : (t : ℂ) • Y ≤ Y := by
      simpa using (smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr ht) hy.1.nonneg)
    rw [Φ.apply_sub,out,add_comm,sub_add_eq_add_sub,le_sub_iff_add_le]
    exact add_le_add (le_refl _) h

end SpinGrouped
