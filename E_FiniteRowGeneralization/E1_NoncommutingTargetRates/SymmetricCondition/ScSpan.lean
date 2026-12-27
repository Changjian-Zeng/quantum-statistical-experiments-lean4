import ScTensor

namespace SymmetricCondition
open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {T I : Type} [Fintype I]

theorem annihilate_summands (Q : T → Matrix I I ℂ) (hQ : ∀ i, (Q i)ᴴ = Q i)
    (hP : ∀ i, Q i * Q i = Q i) (s : Finset T) (X : Matrix I I ℂ)
    (hx : (∑ i ∈ s, Q i) * X = 0) :
    ∀ i ∈ s, Q i * X = 0 := by
  have hz : ∑ i ∈ s, (Q i * X)ᴴ * (Q i * X) = 0 := by
    calc
      _ = Xᴴ * ((∑ i ∈ s, Q i) * X) := by
        rw [Matrix.sum_mul, Matrix.mul_sum]
        exact sum_congr rfl fun i _ => by
          rw [conjTranspose_mul,hQ,Matrix.mul_assoc,← Matrix.mul_assoc (Q i),hP]
      _ = 0 := by rw [hx, Matrix.mul_zero]
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ s) => (posSemidef_conjTranspose_mul_self (Q i * X)).nonneg)).mp hz
  exact fun i hi => Matrix.conjTranspose_mul_self_eq_zero.mp (h i hi)

theorem left_stable_solve (V : Submodule ℂ (Matrix I I ℂ)) (M : Matrix I I ℂ)
    (hm : M ∈ V) (hs : ∀ X ∈ V, M * X ∈ V)
    (hk : ∀ X ∈ V, M * X = 0 → X = 0) :
    ∃ E ∈ V, M * E = M := by
  let f : V →ₗ[ℂ] V := (LinearMap.mulLeft ℂ M).restrict hs
  have h : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hx
    exact Subtype.ext (hk X.val X.property (congrArg Subtype.val hx))
  obtain ⟨E,he⟩ := (LinearMap.injective_iff_surjective.mp h) ⟨M,hm⟩
  exact ⟨E,E.property,congrArg Subtype.val he⟩

theorem generator_projection (Q : T → Matrix I I ℂ) (hQ : ∀ i, (Q i)ᴴ = Q i)
    (hP : ∀ i, Q i * Q i = Q i) (s : Finset T) (U : Set (Matrix I I ℂ))
    (hmem : ∀ i ∈ s, Q i ∈ U)
    (hgen : ∀ X ∈ U, ∃ i ∈ s, Q i * X = X)
    (hstable : ∀ i ∈ s, ∀ X ∈ U, Q i * X ∈ U) :
    ∃ E : Matrix I I ℂ, Eᴴ = E ∧ E * E = E ∧
      LinearMap.range E.mulVecLin = ⨆ i ∈ s, LinearMap.range (Q i).mulVecLin ∧
      E ∈ Submodule.span ℂ U := by
  classical
  let V := Submodule.span ℂ U
  let M := ∑ i ∈ s, Q i
  have hm : M ∈ V := V.sum_mem (fun i hi => Submodule.subset_span (hmem i hi))
  have hs : ∀ X ∈ V, M * X ∈ V := by
    intro X hx
    unfold M
    rw [Matrix.sum_mul]
    refine V.sum_mem fun i hi => ?_
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (hstable i hi _ h)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact V.add_mem hx hy
    | smul a x _ hx => rw [Matrix.mul_smul]; exact V.smul_mem _ hx
  have hann : ∀ X, M * X = 0 → ∀ Y ∈ V, Yᴴ * X = 0 := by
    intro X hx Y hy
    have h := annihilate_summands Q hQ hP s X hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,hi,he⟩ := hgen y hy
      rw [← he,conjTranspose_mul,hQ,Matrix.mul_assoc,h i hi,Matrix.mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [conjTranspose_add,Matrix.add_mul,hx,hy,add_zero]
    | smul a x _ hx => rw [conjTranspose_smul,Matrix.smul_mul,hx,smul_zero]
  have hk : ∀ X ∈ V, M * X = 0 → X = 0 :=
    fun X hX hx => Matrix.conjTranspose_mul_self_eq_zero.mp (hann X hx X hX)
  obtain ⟨E,hE,he⟩ := left_stable_solve V M hm hs hk
  have hf : ∀ Y ∈ V, Eᴴ * Y = Y := by
    intro Y hy
    have h := hann (E-1) (by rw [Matrix.mul_sub,he,Matrix.mul_one,sub_self]) Y hy
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
    simpa using congrArg Matrix.conjTranspose h
  have hstar : Eᴴ = E := by
    have h := hf E hE
    have h' := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul,conjTranspose_conjTranspose,h] at h'
    exact h'.symm
  rw [hstar] at hf
  refine ⟨E,hstar,hf E hE,le_antisymm ?_ ?_,hE⟩
  · rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply]
    clear he hf hstar
    induction hE using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,hi,he⟩ := hgen y hy
      have hh : LinearMap.range (Q i).mulVecLin ≤ ⨆ j ∈ s, LinearMap.range (Q j).mulVecLin :=
        le_iSup₂ (f := fun j (_ : j ∈ s) => LinearMap.range (Q j).mulVecLin) i hi
      apply hh
      exact ⟨y *ᵥ v, by rw [mulVecLin_apply,mulVec_mulVec,he]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mulVec]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mulVec]; exact Submodule.smul_mem _ _ hx
  · refine iSup₂_le fun i hi => ?_
    have h := hf (Q i) (Submodule.subset_span (hmem i hi))
    exact h ▸ (show LinearMap.range (E * Q i).mulVecLin ≤ LinearMap.range E.mulVecLin by
      rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _)

theorem orthogonal_span (P : T → Matrix I I ℂ) (hp : ∀ i, (P i)ᴴ = P i)
    (hi : ∀ i, P i * P i = P i) (s : Finset T) (n : ℕ) :
    ∃ E : Matrix (Fin n → I) (Fin n → I) ℂ, Eᴴ = E ∧ E * E = E ∧
      LinearMap.range E.mulVecLin = ⨆ i ∈ s, LinearMap.range (Tens n (P i)).mulVecLin ∧
      E ∈ Submodule.span ℂ {M | ∃ A : Matrix I I ℂ, (∃ i ∈ s, P i * A = A) ∧ Tens n A = M} := by
  refine generator_projection (fun i => Tens n (P i)) ?_ ?_ s _ ?_ ?_ ?_
  · intro i
    rw [← tens_star,hp]
  · intro i
    rw [← tens_mul,hi]
  · exact fun i h => ⟨P i,⟨i,h,hi i⟩,rfl⟩
  · rintro _ ⟨A,⟨i,h,he⟩,rfl⟩
    exact ⟨i,h,by rw [← tens_mul,he]⟩
  · rintro i h _ ⟨A,_,rfl⟩
    exact ⟨P i * A,⟨i,h,by rw [← Matrix.mul_assoc,hi]⟩,tens_mul n _ _⟩

end SymmetricCondition
