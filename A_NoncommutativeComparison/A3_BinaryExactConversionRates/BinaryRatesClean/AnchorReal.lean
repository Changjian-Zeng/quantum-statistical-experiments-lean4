import Mathlib

noncomputable section
namespace AnchorRates
universe u
open scoped NNReal
set_option maxHeartbeats 1200000

theorem real_structure {A R : Type u} [CommSemiring A] [Algebra ℝ≥0 A] [CommRing R]
    (f : A →+* R) :
    ∃ (_ : Algebra ℝ R), ∀ (r : ℝ≥0) (x : A), f (r • x) = (r:ℝ) • f x := by
  let k := f.comp (algebraMap ℝ≥0 A)
  let g (x : ℝ) := k x.toNNReal - k (-x).toNNReal
  have decomp (x : ℝ) : x = (x.toNNReal : ℝ) - ((-x).toNNReal : ℝ) := by
    rcases le_total 0 x with h|h
    · rw [Real.coe_toNNReal _ h,Real.toNNReal_of_nonpos (neg_nonpos.mpr h),
        NNReal.coe_zero,sub_zero]
    · rw [Real.coe_toNNReal _ (neg_nonneg.mpr h),Real.toNNReal_of_nonpos h,
        NNReal.coe_zero,zero_sub,neg_neg]
  have eval (x : ℝ) (a b : ℝ≥0) (e : x = (a:ℝ) - (b:ℝ)) : g x = k a - k b := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← map_add,← map_add]
    apply congrArg k
    apply NNReal.eq
    rw [NNReal.coe_add,NNReal.coe_add]
    linarith [decomp x]
  have coe (a : ℝ≥0) : g a = k a := by
    rw [eval a a 0 (by simp),map_zero,sub_zero]
  let G : ℝ →+* R := {
    toFun := g
    map_zero' := by simpa using coe 0
    map_one' := by simpa using coe 1
    map_add' := by
      intro x y
      rw [eval (x+y) (x.toNNReal+y.toNNReal) ((-x).toNNReal+(-y).toNNReal) (by
        rw [NNReal.coe_add,NNReal.coe_add]
        linarith [decomp x,decomp y]),map_add,map_add]
      unfold g
      abel
    map_mul' := by
      intro x y
      rw [eval (x*y) (x.toNNReal*y.toNNReal+(-x).toNNReal*(-y).toNNReal)
        (x.toNNReal*(-y).toNNReal+(-x).toNNReal*y.toNNReal) (by
          simp only [NNReal.coe_add,NNReal.coe_mul]
          exact (congrArg₂ (· * ·) (decomp x) (decomp y)).trans (by ring)),
        map_add,map_add,map_mul,map_mul,map_mul,map_mul]
      unfold g
      ring }
  let alg := G.toAlgebra
  refine ⟨alg,?_⟩
  intro r x
  rw [Algebra.smul_def,map_mul,Algebra.smul_def]
  exact congrArg (· * f x) (coe r).symm

end AnchorRates
#print axioms AnchorRates.real_structure
