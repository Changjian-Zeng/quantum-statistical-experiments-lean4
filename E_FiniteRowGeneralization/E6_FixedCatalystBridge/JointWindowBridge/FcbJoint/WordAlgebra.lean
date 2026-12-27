import WordSwap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

noncomputable section
namespace JointOrdered
open NormedSpace
open scoped Pointwise

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (W : Submodule ℝ A) (φ : A →L[ℂ] ℂ)

theorem closure_word (a : A) (ha : a ∈ Submonoid.closure (W : Set A)) :
    ∃ l : List W, a = word W l := by
  induction ha using Submonoid.closure_induction with
  | mem a ha => exact ⟨[⟨a, ha⟩], (mul_one a).symm⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, (word_append W u v).symm⟩

theorem algebra_zero (hz : ∀ l, φ (word W l) = 0)
    (a : A) (ha : a ∈ Algebra.adjoin ℂ (W : Set A)) : φ a = 0 := by
  change a ∈ (Algebra.adjoin ℂ (W : Set A)).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := closure_word W x hx
    exact hz l
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

theorem star_algebra_zero [StarRing A] [StarModule ℂ A]
    (self : ∀ x : W, IsSelfAdjoint (x : A)) (hz : ∀ l, φ (word W l) = 0)
    (a : A) (ha : a ∈ StarAlgebra.adjoin ℂ (W : Set A)) : φ a = 0 := by
  have sub : star (W : Set A) ⊆ (W : Set A) := by
    intro x hx
    change star x ∈ W at hx
    have h : star (star x) = star x := self ⟨star x, hx⟩
    rw [star_star] at h
    rw [h]
    exact hx
  change a ∈ (StarAlgebra.adjoin ℂ (W : Set A)).toSubalgebra at ha
  rw [StarAlgebra.adjoin_toSubalgebra, Set.union_eq_self_of_subset_right sub] at ha
  exact algebra_zero W φ hz a ha

variable [CompleteSpace A]

theorem continue_exp {U : Set W} (hu : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ x ∈ U, φ (exp (x : A)) = 0) (y : W) : φ (exp (y : A)) = 0 := by
  let f : W → ℂ := fun x => φ (exp (x : A))
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    exact (φ.restrictScalars ℝ).analyticAt _ |>.comp
      ((exp_analytic (𝕂 := ℝ) (x : A)).comp (W.subtypeL.analyticAt x))
  obtain ⟨x, hx⟩ := hne
  have he : f = fun _ => 0 := hf.eq_of_eventuallyEq (fun _ _ => analyticAt_const)
    (Filter.eventually_of_mem (hu.mem_nhds hx) (fun z h => hz z h))
  exact congrFun he y

theorem exp_moments (hz : ∀ x : W, φ (exp (x : A)) = 0) (n : ℕ) (x : W) :
    φ ((x : A) ^ n) = 0 := by
  have aux (m : ℕ) (t : ℝ) : φ (exp (t • (x : A)) * (x : A) ^ m) = 0 := by
    induction m generalizing t with
    | zero => rw [pow_zero, mul_one]; exact hz (t • x)
    | succ m ih =>
      have d := (hasDerivAt_exp_smul_const (x : A) t).mul_const ((x : A) ^ m)
      rw [pow_succ', ← mul_assoc]
      exact derivative_zero φ d ih
  simpa using aux n 0

theorem open_to_star [StarRing A] [StarModule ℂ A]
    (self : ∀ x : W, IsSelfAdjoint (x : A)) (br : ClosedBrackets W)
    {U : Set W} (hu : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ x ∈ U, φ (exp (x : A)) = 0)
    (a : A) (ha : a ∈ StarAlgebra.adjoin ℂ (W : Set A)) : φ a = 0 :=
  star_algebra_zero W φ self
    (ordered_zero W φ br (exp_moments W φ (continue_exp W φ hu hne hz))) a ha

end JointOrdered