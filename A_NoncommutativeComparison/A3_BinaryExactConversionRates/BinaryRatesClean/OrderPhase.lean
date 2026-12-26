import FieldOps

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} [Fintype D]

theorem order_rz_mono (s : D ⊕ D →₀ ℕ) (c : ℂ) :
    rz (monomial s c) = ((∑ i, s (Sum.inl i) : ℕ) : Poly D) * monomial s c := by
  simp only [rz, dz, X_mul_pderiv_monomial, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]

omit [Fintype D] in
theorem coeff_nat_mul (s : D ⊕ D →₀ ℕ) (n : ℕ) (f : Poly D) :
    ((n : Poly D) * f).coeff s = (n : ℂ) * f.coeff s := by
  rw [← map_natCast (C : ℂ →+* Poly D), coeff_C_mul]

theorem charge_coeff (s : D ⊕ D →₀ ℕ) (f : Poly D) :
    (charge f).coeff s =
      (((∑ i, s (Sum.inl i) : ℕ) : ℂ) - ((∑ i, s (Sum.inr i) : ℕ) : ℂ)) * f.coeff s := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    simp only [charge, order_rz_mono, rb_mono, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_nat_mul, coeff_monomial]
    by_cases h : t = s
    · subst t
      rw [sub_mul]
    · simp [h]
  | add f g a b => simp only [charge_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, a, b, mul_add]

theorem order_support {m : ℕ} {f : Poly D} (h : Order m f) {s : D ⊕ D →₀ ℕ}
    (hs : s ∈ f.support) :
    (∑ i, s (Sum.inl i)) = m + ∑ i, s (Sum.inr i) := by
  have e := congrArg (fun p : Poly D => p.coeff s) h
  rw [charge_coeff, coeff_nat_mul] at e
  have q := sub_eq_iff_eq_add.mp (mul_right_cancel₀ (mem_support_iff.mp hs) e)
  exact_mod_cast q

theorem order_mono_phase {m : ℕ} {s : D ⊕ D →₀ ℕ}
    (h : (∑ i, s (Sum.inl i)) = m + ∑ i, s (Sum.inr i)) (d : ℂ)
    (z : D → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ev (c • z) (monomial s d) = c ^ m * ev z (monomial s d) := by
  have u (n : ℕ) : c ^ n * star (c ^ n) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hc,
      one_pow, one_pow, Complex.ofReal_one]
  rw [mono_ev, mono_ev]
  simp only [powerPair, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, star_mul, h, pow_add]
  let n := ∑ i, s (Sum.inr i)
  conv_rhs => rw [← one_mul (c ^ m), ← u n]
  unfold n
  ring

theorem order_phase {m : ℕ} {f : Poly D} (h : Order m f)
    (z : D → ℂ) {c : ℂ} (hc : ‖c‖ = 1) : ev (c • z) f = c ^ m * ev z f := by
  rw [MvPolynomial.as_sum f, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hs => order_mono_phase (order_support h hs) _ z hc

end SphereCalculus

#print axioms SphereCalculus.order_rz_mono
#print axioms SphereCalculus.coeff_nat_mul
#print axioms SphereCalculus.charge_coeff
#print axioms SphereCalculus.order_support
#print axioms SphereCalculus.order_mono_phase
#print axioms SphereCalculus.order_phase
