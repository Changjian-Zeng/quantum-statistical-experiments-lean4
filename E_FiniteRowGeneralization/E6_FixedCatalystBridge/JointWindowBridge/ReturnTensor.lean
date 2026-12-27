import ReturnIntersection
import ReturnShort

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {F E I : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    {b r : ℕ} {J Z : Matrix (Fin b) (Fin r) ℂ} {D : Matrix (Fin b) (Fin b) ℂ}

theorem short_tensor_order {P : Matrix F F ℂ} (hj : Jᴴ * J = 1)
    (hD : D.PosSemidef) (hz : D * Z = J) (hp : P.PosDef)
    (T : Matrix (F × Fin r) (F × Fin r) ℂ) :
    ((1 : Matrix F F ℂ) ⊗ₖ J) * T * ((1 : Matrix F F ℂ) ⊗ₖ J)ᴴ ≤ P ⊗ₖ D ↔
    T ≤ P ⊗ₖ (Jᴴ * Z)⁻¹ := by
  have hh : (P ⊗ₖ D) * (P⁻¹ ⊗ₖ Z) = (1 : Matrix F F ℂ) ⊗ₖ J := by
    rw [← mul_kronecker_mul,hz,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)]
  rw [shorted_order_iff (hp.posSemidef.kronecker hD) hh
    (loss_isometry_inj (steady_tensor_iso F hj))]
  apply iff_of_eq
  apply congrArg (fun W => T ≤ W)
  rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]
  have h := layer_solution_pd hD hz (loss_isometry_inj hj)
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
    one_kronecker_one]

omit [DecidableEq E] in
theorem output_slice (Q : Matrix E E ℂ) (v : E × Fin b → ℂ)
    (h : v ∈ LinearMap.range (Q ⊗ₖ D).mulVecLin) (t : E) :
    ∃ z, D *ᵥ z = fun w => v (t,w) := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨fun w => ∑ s, Q t s * x (s,w),?_⟩
  funext w
  simp only [mulVecLin_apply,mulVec,dotProduct,Finset.mul_sum,
    Fintype.sum_prod_type,kronecker_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

theorem output_lift {v : E × Fin b → ℂ}
    (h : ∀ t : E, J *ᵥ (Jᴴ *ᵥ (fun w => v (t,w))) = fun w => v (t,w)) :
    ((1 : Matrix E E ℂ) ⊗ₖ J) *ᵥ (((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ *ᵥ v) = v := by
  rw [mulVec_mulVec,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]
  funext ⟨t,w⟩
  have hh := congrFun (h t) w
  rw [mulVec_mulVec] at hh
  simpa [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    ite_mul] using hh

theorem shared_columns (Φ : CPTPMap (F × Fin b) (E × Fin b))
    (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ) (A : I → Space b)
    (hp : ∀ i, (P i).PosDef) (ha : ∀ i, (A i).PosSemidef)
    (he : ∀ i, Φ.apply (P i ⊗ₖ A i) = Q i ⊗ₖ A i)
    (Zs : I → Matrix (Fin b) (Fin r) ℂ) (hz : ∀ i, A i * Zs i = J)
    (hw : ∀ x, (∀ i, ∃ z, A i *ᵥ z = x) → J *ᵥ (Jᴴ *ᵥ x) = x)
    (j : Fin Φ.krausLen) :
    let U := (1 : Matrix F F ℂ) ⊗ₖ J
    let V := (1 : Matrix E E ℂ) ⊗ₖ J
    V * (Vᴴ * Φ.kraus j * U) = Φ.kraus j * U := by
  intro U V
  apply Matrix.ext_of_mulVec_single
  intro l
  let x := U *ᵥ Pi.single l 1
  have hin (i : I) : x ∈ LinearMap.range (P i ⊗ₖ A i).mulVecLin := by
    refine ⟨((P i)⁻¹ ⊗ₖ Zs i) *ᵥ Pi.single l 1,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,← mul_kronecker_mul,hz i,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hp i).isUnit)]
  have hout (i : I) : Φ.kraus j *ᵥ x ∈ LinearMap.range (Q i ⊗ₖ A i).mulVecLin := by
    rw [← he]
    exact kraus_mem_range Φ ((hp i).posSemidef.kronecker (ha i)) j (hin i)
  simp only [← mulVec_mulVec]
  exact output_lift (J := J) (v := Φ.kraus j *ᵥ x)
    fun t => hw _ fun i => output_slice (Q i) _ (hout i) t

end LieMemory
