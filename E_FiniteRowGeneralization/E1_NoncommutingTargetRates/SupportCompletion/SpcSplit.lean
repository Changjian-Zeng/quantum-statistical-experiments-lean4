import CentralTargetRates

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [Fintype D] [DecidableEq D]

theorem section_matrix {B : Type} [Fintype B] [DecidableEq B] (R : Matrix B D ℂ) :
    ∃ G : Matrix D B ℂ, R * G * R = R := by
  let f := Matrix.toLin' R
  obtain ⟨a,ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b,hb⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  obtain ⟨G,hG⟩ := Matrix.toLin'.surjective (a ∘ₗ b)
  refine ⟨G,Matrix.toLin'.injective ?_⟩
  rw [toLin'_mul,toLin'_mul,hG]
  change (f ∘ₗ (a ∘ₗ b)) ∘ₗ f = f
  apply LinearMap.ext
  intro x
  have he : b (f x) = f.rangeRestrict x := LinearMap.congr_fun hb (f.rangeRestrict x)
  have hy : f (a (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun ha (f.rangeRestrict x))
  simp only [LinearMap.comp_apply,he,hy]

variable [Fintype T] [DecidableEq T]

theorem slot_split (P : T → Sq D) (hp : ∀ i, P i * P i = P i) (s : Finset T) :
    ∃ A : Unit ⊕ T → Sq D, (∑ a, A a) = 1 ∧
      (∀ i ∈ s, P i * A (.inl ()) = A (.inl ())) ∧
      (∀ i, A (.inr i) * P i = 0) ∧ (∀ i ∉ s, A (.inr i) = 0) := by
  let Q (i : T) := if i ∈ s then 1-P i else 0
  let R : Matrix (T × D) D ℂ := Matrix.of fun b j => Q b.1 b.2 j
  obtain ⟨G,hG⟩ := section_matrix R
  let B (i : T) := G.submatrix id (Prod.mk i) * Q i
  have hs : ∑ i, B i = G * R := by
    ext x y
    simp only [B,R,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      submatrix_apply,id_eq,Matrix.of_apply]
  refine ⟨Sum.elim (fun _ => 1-G*R) B,?_,?_,?_,?_⟩
  · simp [Fintype.sum_sum_type,hs]
  · intro i hi
    have h : R * (1-G*R) = 0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hG,sub_self]
    have e : (1-P i) * (1-G*R) = 0 := by
      ext x y
      have q := congrArg (fun z => z (i,x) y) h
      simpa [Matrix.mul_apply,R,Q,hi] using q
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at e
    exact e.symm
  · intro i
    change B i * P i = _
    by_cases hi : i ∈ s
    · simp [B,Q,hi,Matrix.mul_assoc,Matrix.sub_mul,hp i]
    simp [B,Q,hi]
  intro i hi
  simp [B,Q,hi]

omit [DecidableEq D] in
theorem range_fix (X : Sq D) :
    Ortho (LinearMap.range X.mulVecLin) * X = X := by
  let S := LinearMap.range X.mulVecLin
  obtain ⟨_,hP,hr⟩ := ortho_spec S
  apply Matrix.mulVec_injective
  funext x
  have h : X *ᵥ x ∈ LinearMap.range (Ortho S).mulVecLin := by
    rw [hr]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h
  change Ortho S *ᵥ y = _ at hy
  rw [← Matrix.mulVec_mulVec,← hy,Matrix.mulVec_mulVec]
  exact congrArg (fun A => A *ᵥ y) hP

end SupportCompletion
