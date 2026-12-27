import ScSpan

namespace SymmetricCondition
open Matrix Finset

variable {I : Type} [Fintype I]

scoped notation "PowSpace" => (fun {ι : Type} (n : ℕ) (S : Submodule ℂ (ι → ℂ)) =>
  Submodule.span ℂ (Set.range (fun (f : Fin n → S) (x : Fin n → ι) =>
    ∏ l, Subtype.val (f l) (x l))))

theorem tensor_range (P : Matrix I I ℂ) (n : ℕ) :
    LinearMap.range (Tens n P).mulVecLin = PowSpace n (LinearMap.range P.mulVecLin) := by
  classical
  apply le_antisymm
  · rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨y,rfl⟩
    apply Submodule.subset_span
    exact ⟨fun l => ⟨P.col (y l), ⟨Pi.single (y l) 1, Matrix.mulVec_single_one P _⟩⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨f,rfl⟩
    have hf : ∀ l, (f l).val ∈ LinearMap.range P.mulVecLin := fun l => (f l).property
    choose g hg using hf
    refine ⟨fun x => ∏ l, g l (x l),?_⟩
    funext x
    simp only [← hg, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.prod_sum, prod_mul_distrib]

theorem projection_exists (S : Submodule ℂ (I → ℂ)) :
    ∃ P : Matrix I I ℂ, Pᴴ = P ∧ P * P = P ∧ LinearMap.range P.mulVecLin = S := by
  classical
  let e := WithLp.linearEquiv 2 ℂ (I → ℂ)
  let U : Submodule ℂ (EuclideanSpace ℂ I) := S.comap e.toLinearMap
  obtain ⟨P,hP⟩ := Matrix.toEuclideanLin.surjective U.starProjection.toLinearMap
  have hact (x : I → ℂ) : P *ᵥ x = e (U.starProjection (e.symm x)) := by
    exact congrArg e (LinearMap.congr_fun hP (e.symm x))
  have him (x : I → ℂ) : P *ᵥ x ∈ S := by
    rw [hact]
    exact U.starProjection_apply_mem (e.symm x)
  have hfix (x : I → ℂ) (hx : x ∈ S) : P *ᵥ x = x := by
    have hy : e.symm x ∈ U := by
      change e (e.symm x) ∈ S
      rwa [e.apply_symm_apply]
    rw [hact,Submodule.starProjection_eq_self_iff.mpr hy,e.apply_symm_apply]
  refine ⟨P,?_,?_,le_antisymm ?_ ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hP]
    exact ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp U.starProjection_isSymmetric)
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, hfix _ (him x)]
  · rintro _ ⟨x,rfl⟩
    exact him x
  · intro x hx
    exact ⟨x,hfix x hx⟩

theorem projection_mul_of_le {P Q : Matrix I I ℂ} (hP : P * P = P)
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * Q = Q := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self Q.mulVecLin x)
  change P *ᵥ y = Q *ᵥ x at hy
  rw [← Matrix.mulVec_mulVec,← hy,Matrix.mulVec_mulVec,hP]

theorem projection_unique {P Q : Matrix I I ℂ} (hp : Pᴴ = P) (hi : P * P = P)
    (hq : Qᴴ = Q) (hj : Q * Q = Q)
    (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) :
    P = Q := by
  have he := congrArg Matrix.conjTranspose (projection_mul_of_le hj h.le)
  rwa [Matrix.conjTranspose_mul,hp,hq,projection_mul_of_le hi h.ge,eq_comm] at he

end SymmetricCondition
