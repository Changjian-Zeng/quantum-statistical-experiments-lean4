import OrderPhase

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} [Fintype D]

theorem bi_mono {l n : ℕ} {s : D ⊕ D →₀ ℕ} (c : ℂ)
    (a : (∑ i, s (Sum.inl i)) = l) (b : (∑ i, s (Sum.inr i)) = n) :
    BiOrder l n (monomial s c) := by
  rw [BiOrder, order_rz_mono, rb_mono, a, b]
  exact ⟨rfl, rfl⟩

theorem bi_coeff (s : D ⊕ D →₀ ℕ) (f : Poly D) :
    (rz f).coeff s = ((∑ i, s (Sum.inl i) : ℕ) : ℂ) * f.coeff s ∧
    (rb f).coeff s = ((∑ i, s (Sum.inr i) : ℕ) : ℂ) * f.coeff s := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [order_rz_mono, rb_mono, coeff_nat_mul, coeff_nat_mul, coeff_monomial]
    by_cases h : t = s
    · subst t
      exact ⟨rfl, rfl⟩
    · simp [h]
  | add f g a b =>
    have z : rz (f + g) = rz f + rz g := by
      simp only [rz, dz, map_add, mul_add, Finset.sum_add_distrib]
    have r : rb (f + g) = rb f + rb g := by
      simp only [rb, db, map_add, mul_add, Finset.sum_add_distrib]
    simp only [z, r, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, a.1, a.2, b.1, b.2, mul_add]
    exact ⟨trivial, trivial⟩

theorem bi_support {l n : ℕ} {f : Poly D} :
    BiOrder l n f ↔ ∀ s ∈ f.support,
      (∑ i, s (Sum.inl i)) = l ∧ (∑ i, s (Sum.inr i)) = n := by
  constructor
  · rintro ⟨u,v⟩ s hs
    have e := bi_coeff s f
    rw [u, v, coeff_nat_mul, coeff_nat_mul] at e
    have p := mem_support_iff.mp hs
    exact ⟨Nat.cast_injective (R := ℂ) (mul_right_cancel₀ p e.1.symm),
      Nat.cast_injective (R := ℂ) (mul_right_cancel₀ p e.2.symm)⟩
  · intro h
    constructor
    · apply MvPolynomial.ext
      intro s
      rw [(bi_coeff s f).1, coeff_nat_mul]
      by_cases p : s ∈ f.support
      · rw [(h s p).1]
      · rw [notMem_support_iff.mp p, mul_zero, mul_zero]
    · apply MvPolynomial.ext
      intro s
      rw [(bi_coeff s f).2, coeff_nat_mul]
      by_cases p : s ∈ f.support
      · rw [(h s p).2]
      · rw [notMem_support_iff.mp p, mul_zero, mul_zero]

end SphereCalculus

#print axioms SphereCalculus.bi_mono
#print axioms SphereCalculus.bi_coeff
#print axioms SphereCalculus.bi_support
