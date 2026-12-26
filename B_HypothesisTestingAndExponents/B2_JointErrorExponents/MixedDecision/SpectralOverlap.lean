import SpectralLoss

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

def groupProjection (V : Matrix H A ℂ) (g : A → I) (i : I) := V * mask g i * Vᴴ

omit [Fintype I] [Fintype H] [DecidableEq H] in
theorem group_isHermitian (V : Matrix H A ℂ) (g : A → I) (i : I) :
    (groupProjection V g i).IsHermitian := by
  unfold Matrix.IsHermitian groupProjection
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,mask_self,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq H] in
theorem group_idempotent {V : Matrix H A ℂ} {g : A → I} (hg : grouped (Vᴴ * V) g)
    (i : I) : groupProjection V g i * groupProjection V g i = groupProjection V g i := by
  calc
    _ = V * (mask g i * (Vᴴ * V) * mask g i) * Vᴴ := by
      simp only [groupProjection,Matrix.mul_assoc]
    _ = _ := by rw [mask_compress hg i]; rfl

omit [Fintype I] [DecidableEq H] in
theorem group_overlap (V : Matrix H A ℂ) (g : A → I) (i j : I) :
    (groupProjection V g i * groupProjection V g j).trace.re =
      ∑ b, if g b = j then ∑ a, if g a = i then ‖(Vᴴ * V) a b‖^2 else 0 else 0 := by
  have he : groupProjection V g j = spectralPart V g (fun _ => 1) j := by
    simp [spectralPart,groupProjection,mask]
  rw [he,part_success]
  have hr : Vᴴ * groupProjection V g i * V = (Vᴴ * V)ᴴ * mask g i * (Vᴴ * V) := by
    simp only [groupProjection,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hr]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [one_mul,Matrix.mul_apply,Complex.re_sum]
  split
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mask,Matrix.mul_diagonal,conjTranspose_apply]
    by_cases h : g a = i
    · rw [ite_eq_left h,ite_eq_left h,mul_one,mul_comm,Complex.star_def,
        Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    simp [h]
  rfl

omit [Fintype I] [DecidableEq H] in
theorem overlap_block {V : Matrix H A ℂ} {g : A → I} (hg : grouped (Vᴴ * V) g) (i j : I) :
    (if i = j then 0 else (groupProjection V g i * groupProjection V g j).trace.re) =
      ∑ b, if g b = j then ∑ a, if g a = i then cross (Vᴴ * V) a b ^ 2 else 0 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,eq_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    next hb =>
      refine Finset.sum_eq_zero fun a _ => ?_
      split
      next ha => simp [cross,hg a b (ha.trans hb.symm),Matrix.one_apply]
      rfl
    rfl
  rw [ite_eq_right h,group_overlap]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  next hb =>
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    next ha =>
      have ne : a ≠ b := by intro k; exact h (ha.symm.trans ((congrArg g k).trans hb))
      simp [cross,ne]
    rfl
  rfl

omit [DecidableEq H] in
theorem deviation_trace {V : Matrix H A ℂ} {g : A → I} (hg : grouped (Vᴴ * V) g) :
    deviation (Vᴴ * V)^2 =
      ∑ i, ∑ j, if i = j then 0 else (groupProjection V g i * groupProjection V g j).trace.re := by
  rw [deviation,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  simp only [overlap_block hg]
  have h (i : I) :
      (∑ j, ∑ b, if g b = j then ∑ a, if g a = i then cross (Vᴴ * V) a b ^ 2 else 0 else 0) =
      ∑ b, ∑ a, if g a = i then cross (Vᴴ * V) a b ^ 2 else 0 := by
    rw [Finset.sum_comm]
    simp
  simp only [h]
  rw [Finset.sum_comm (f := fun i b => ∑ a, if g a = i then cross (Vᴴ * V) a b ^ 2 else 0),
    Finset.sum_comm (f := fun a b => cross (Vᴴ * V) a b ^ 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (f := fun i a => if g a = i then cross (Vᴴ * V) a b ^ 2 else 0)]
  simp

end MultipleDecisions
