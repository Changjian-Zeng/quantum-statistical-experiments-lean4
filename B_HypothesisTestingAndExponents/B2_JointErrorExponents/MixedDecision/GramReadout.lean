import GramWeight

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius NNReal

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

omit [DecidableEq H] in
theorem orthogonal_frame (V : Matrix H A ℂ) {T : Mat A} (ht : Tᴴ * T = Vᴴ * V)
    (hi : IsUnit T) : ∃ W : Matrix H A ℂ, Wᴴ * W = 1 ∧ W * T = V := by
  obtain ⟨t,rfl⟩ := hi
  let S := (↑t⁻¹ : Mat A)
  have l : S * (t : Mat A) = 1 := t.inv_val
  have r : (t : Mat A) * S = 1 := t.val_inv
  refine ⟨V * S,?_,by rw [Matrix.mul_assoc,l,Matrix.mul_one]⟩
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Sᴴ Vᴴ V,← ht,
    Matrix.mul_assoc,Matrix.mul_assoc,r,Matrix.mul_one,← conjTranspose_mul,r,conjTranspose_one]

omit [Fintype I] in
theorem mask_positive (g : A → I) (i : I) : (mask g i).PosSemidef := by
  have h : (mask g i)ᴴ * mask g i = mask g i := by
    rw [mask_self]
    have ho : grouped (1 : Mat A) g := fun _ _ _ => Matrix.one_apply
    simpa using mask_compress ho i
  exact h ▸ posSemidef_conjTranspose_mul_self (mask g i)

omit [Fintype A] in
theorem mask_total (g : A → I) : ∑ i, mask g i = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst b
    simp [mask]
  simp [mask,h]

theorem remainder_positive {W : Matrix H A ℂ} (h : Wᴴ * W = 1) :
    (1 - W * Wᴴ).PosSemidef := by
  have q := posSemidef_conjTranspose_mul_self (1 - W * Wᴴ)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_assoc W Wᴴ (W * Wᴴ),← Matrix.mul_assoc Wᴴ W Wᴴ,h,Matrix.one_mul,sub_self,
    sub_zero] at q
  exact q

theorem frame_test [Nonempty I] (g : A → I) {W : Matrix H A ℂ} (h : Wᴴ * W = 1) :
    ∃ M : Test I H, ∀ i, Wᴴ * M.op i * W = mask g i := by
  let j := Classical.arbitrary I
  let N := fun i => W * mask g i * Wᴴ + if i = j then 1 - W * Wᴴ else 0
  have hp (i) : (N i).PosSemidef := by
    apply (mask_positive g i |>.mul_mul_conjTranspose_same W).add
    split
    · exact remainder_positive h
    exact PosSemidef.zero
  have hs : ∑ i, N i = 1 := by
    simp only [N,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,mask_total,
      Matrix.mul_one,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,add_sub_cancel]
  refine ⟨⟨N,hp,hs⟩,fun i => ?_⟩
  change Wᴴ * N i * W = _
  have hr : Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,Matrix.one_mul,sub_self]
  have hh : Wᴴ * (W * mask g i * Wᴴ) * W = mask g i := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]
  rw [show N i = _ from rfl, Matrix.mul_add,Matrix.add_mul,hh]
  split <;> simp [hr]

omit [Fintype I] in
theorem mask_diagonal (g : A → I) (T : Mat A) (b : A) :
    ((Tᴴ * mask g (g b) * T) b b).re =
      ∑ a, if g a = g b then ‖T a b‖^2 else 0 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mask,Matrix.mul_diagonal,conjTranspose_apply]
  by_cases e : g a = g b
  · rw [ite_eq_left e,ite_eq_left e,mul_one,mul_comm,Complex.star_def,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp [e]

omit [Fintype I] in
theorem column_leftover (g : A → I) (F : Mat A) (b : A)
    (h : (((1+F : Mat A)ᴴ * (1+F : Mat A)) b b).re = 1) :
    1 - (((1+F : Mat A)ᴴ * mask g (g b) * (1+F : Mat A)) b b).re ≤ ∑ a, ‖F a b‖^2 := by
  rw [mask_diagonal,← h,gram_diag,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases e : g a = g b
  · rw [ite_eq_left e,sub_self]
    exact sq_nonneg _
  have ne : a ≠ b := fun h => e (congrArg g h)
  simp [e,ne]

end MultipleDecisions
