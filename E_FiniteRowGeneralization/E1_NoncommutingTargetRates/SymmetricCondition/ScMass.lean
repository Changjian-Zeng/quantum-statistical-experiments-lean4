import ScWeights

namespace SymmetricCondition
open Finset MvPolynomial
variable {σ : Type}

scoped notation "Mass" => (fun {ι : Type} (u : (ι →₀ ℕ) → ℝ) (p : MvPolynomial ι ℂ) =>
  ∑ a ∈ MvPolynomial.support p, ‖AddMonoidAlgebra.coeff p a‖ * u a)
scoped notation "Scale" => (fun {ι : Type} (b : ℝ) (a : ι →₀ ℕ) => b ^ Finsupp.degree a)

variable {u v : (σ →₀ ℕ) → ℝ} {p q : MvPolynomial σ ℂ}

theorem mass_nonneg (hu : ∀ a, 0 ≤ u a) (p : MvPolynomial σ ℂ) : 0 ≤ Mass u p :=
  sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (hu a)

theorem mass_mono (p : MvPolynomial σ ℂ) (h : ∀ a ∈ p.support, u a ≤ v a) :
    Mass u p ≤ Mass v p :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (norm_nonneg _)

theorem mass_enlarge {s : Finset (σ →₀ ℕ)} (h : p.support ⊆ s) :
    Mass u p = ∑ a ∈ s, ‖p.coeff a‖ * u a := by
  refine sum_subset h fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, norm_zero, zero_mul]

theorem mass_add (hu : ∀ a, 0 ≤ u a) (p q : MvPolynomial σ ℂ) :
    Mass u (p+q) ≤ Mass u p + Mass u q := by
  classical
  rw [mass_enlarge support_add, mass_enlarge (subset_union_left (s₂ := q.support)),
    mass_enlarge (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← add_mul]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hu a)

theorem mass_sum {ι : Type} (hu : ∀ a, 0 ≤ u a) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    Mass u (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Mass u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (mass_add hu _ _).trans (add_le_add le_rfl ih)

theorem mass_sub (hu : ∀ a, 0 ≤ u a) (p q : MvPolynomial σ ℂ) :
    Mass u (p-q) ≤ Mass u p + Mass u q := by
  rw [sub_eq_add_neg]
  simpa using mass_add hu p (-q)

theorem mass_single (u : (σ →₀ ℕ) → ℝ) (a : σ →₀ ℕ) (z : ℂ) :
    Mass u (monomial a z) = ‖z‖ * u a := by
  classical
  by_cases hz : z = 0 <;> simp [hz, support_monomial,coeff_monomial]

theorem mass_shift (hu : ∀ a, 0 ≤ u a) (hm : ∀ a b, u (a+b) = u a * u b)
    (d : σ →₀ ℕ) (z : ℂ) (p : MvPolynomial σ ℂ) :
    Mass u (monomial d z * p) ≤ ‖z‖ * u d * Mass u p := by
  conv_lhs => rw [p.as_sum,mul_sum]
  refine (mass_sum hu _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [monomial_mul_monomial,mass_single,hm,norm_mul]
  exact le_of_eq (by ring)

theorem mass_product (hu : ∀ a, 0 ≤ u a) (hm : ∀ a b, u (a+b) = u a * u b)
    (p q : MvPolynomial σ ℂ) : Mass u (p*q) ≤ Mass u p * Mass u q := by
  conv_lhs => rw [p.as_sum,sum_mul]
  refine (mass_sum hu _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun a _ => mass_shift hu hm a _ _

theorem mass_tail {a : σ →₀ ℕ} (ha : a ∈ p.support) (u : (σ →₀ ℕ) → ℝ) :
    Mass u (p - monomial a (p.coeff a)) + ‖p.coeff a‖ * u a = Mass u p := by
  classical
  have ht : (p - monomial a (p.coeff a)).support ⊆ p.support.erase a := by
    intro b hb
    rw [mem_support_iff, coeff_sub, coeff_monomial] at hb
    by_cases h : a = b
    · subst b; simp at hb
    · exact mem_erase.mpr ⟨Ne.symm h, mem_support_iff.mpr (by simpa [h] using hb)⟩
  rw [mass_enlarge ht]
  dsimp only
  rw [← sum_erase_add _ (fun b => ‖p.coeff b‖ * u b) ha]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  simp [coeff_monomial, Ne.symm (mem_erase.mp hb).1]

theorem scale_nn {B : ℝ} (hB : 0 ≤ B) (a : σ →₀ ℕ) : 0 ≤ Scale B a :=
  pow_nonneg hB _

theorem scale_mul (B : ℝ) (a b : σ →₀ ℕ) : Scale B (a+b) = Scale B a * Scale B b := by
  simp [pow_add]

theorem mass_scale {A B : ℝ} (ha : 0 ≤ A) (h : A ≤ B) (p : MvPolynomial σ ℂ) :
    Mass (Scale A) p ≤ Mass (Scale B) p :=
  mass_mono p fun _ _ => pow_le_pow_left₀ ha h _

theorem mass_one (B : ℝ) : Mass (Scale B) (1 : MvPolynomial σ ℂ) = 1 := by
  rw [← C_1, ← monomial_zero', mass_single]
  simp

end SymmetricCondition
