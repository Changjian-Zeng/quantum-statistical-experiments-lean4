import QuantumCommon.AtAngleDiag
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

theorem atAngle_rotate_spec (U : Sq I) (hu : Uᴴ * U = 1)
    (w : I → ℝ) (v : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hv : ∀ i, 0 < v i) (hi : Function.Injective v)
    (hc : ∀ j, 0 < w j → ∃ i, v i = w j) (ht : ∀ i, ∃ j, w j = v i) :
    AtSpectrum (U * diagonal (fun j => (w j : ℂ)) * Uᴴ) v
      (fun i => U * atAngleMask w (v i) * Uᴴ) := by
  refine ⟨hv,hi,fun i => ?_,fun i => ?_,fun i => ?_,fun i j hij => ?_,?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (atAngle_mask_herm w _).eq, Matrix.mul_assoc]
  · rw [atAngle_rotate U hu, atAngle_mask_mul, ite_eq_left rfl]
  · intro e
    have he := congrArg (fun X => Uᴴ * X * U) e
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at he
    exact atAngle_mask_ne w _ (ht i) he
  · rw [atAngle_rotate U hu, atAngle_mask_mul, ite_eq_right (hi.ne hij), Matrix.mul_zero, Matrix.zero_mul]
  · rw [← atAngle_mask_sum w v hw hv hi hc, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem atAngle_spectrum_bound {M : Sq I} (h : M.PosSemidef) :
    ∃ (α : Type) (_ : Fintype α) (v : α → ℝ) (E : α → Sq I),
      AtSpectrum M v E ∧ Fintype.card α ≤ Fintype.card I := by
  classical
  let w := h.1.eigenvalues
  let s := (Finset.univ.image w).filter (fun t => 0 < t)
  let v : s → ℝ := fun i => i.val
  let U : Sq I := h.1.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hm : M = U * diagonal (fun i => (w i : ℂ)) * Uᴴ := h.1.spectral_theorem
  refine ⟨s,inferInstance,v,fun i => U * atAngleMask w (v i) * Uᴴ,?_,?_⟩
  · rw [hm]
    refine atAngle_rotate_spec U hu w v h.eigenvalues_nonneg
      (fun i => (Finset.mem_filter.mp i.property).2) Subtype.val_injective ?_ ?_
    · intro j hj
      exact ⟨⟨w j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),hj⟩⟩, rfl⟩
    · intro i
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp i.property).1
      exact ⟨j,hj⟩
  · rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

theorem atAngle_spectrum {M : Sq I} (h : M.PosSemidef) :
    ∃ (α : Type) (_ : Fintype α) (v : α → ℝ) (E : α → Sq I), AtSpectrum M v E := by
  obtain ⟨α,a,v,E,hs,_⟩ := atAngle_spectrum_bound h
  exact ⟨α,a,v,E,hs⟩

end QuantumCommon
