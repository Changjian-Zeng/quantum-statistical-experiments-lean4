import CentralTargetRates

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

variable {σ T ι : Type}
local notation "Poly" => MvPolynomial σ ℂ

theorem glue_linear_span {p : Poly} (hp : p.IsHomogeneous 1) :
    p ∈ Submodule.span ℂ (Set.range X : Set Poly) := by
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro a ha
  have h : Finsupp.degree a = 1 := by
    by_contra hn
    exact (mem_support_iff.mp ha) (hp.coeff_eq_zero hn)
  have hz : a ≠ 0 := fun he => by simp [he] at h
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hz
  have hi' := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have he := hi'.eq_or_lt.resolve_right (fun ht => by
    have hd := Finsupp.degree_strictMono ht
    rw [Finsupp.degree_single,h] at hd
    exact lt_irrefl _ hd)
  rw [← he,← mul_one (p.coeff _),← C_mul_monomial,← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem glue_span_ideal {s : Set Poly} {p : Poly} (hp : p ∈ Submodule.span ℂ s) :
    p ∈ Ideal.span s := by
  induction hp using Submodule.span_induction with
  | mem _ h => exact Ideal.subset_span h
  | zero => exact Ideal.zero_mem _
  | add _ _ _ _ h g => exact Ideal.add_mem _ h g
  | smul z p _ h =>
    rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ h

theorem glue_pow_mono {I J : Ideal Poly} (h : I ≤ J) (n : ℕ) : I^n ≤ J^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih h

theorem glue_linear_action {τ : Type} (f : Poly →ₗ[ℂ] MvPolynomial τ ℂ) {p : Poly}
    (hp : p.IsHomogeneous 1) :
    aeval (fun i => f (X i)) p = f p := by
  have h := glue_linear_span hp
  clear hp
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [aeval_X]
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,map_add,h,g]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

end LocalPolynomialInterpolation
