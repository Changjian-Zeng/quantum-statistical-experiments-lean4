import TangentRules

noncomputable section
namespace SphereCalculus
open MvPolynomial Matrix

variable {D : Type} [Fintype D]

theorem row_expansion (f : Poly D) :
    (∑ j, X (Sum.inr j) * tang j f) =
      (1 - ∑ j : D, X (Sum.inr j) * X (Sum.inl j)) * rb f := by
  simp only [tang, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sub_mul, one_mul]
  rfl

theorem row_shift (f : Poly D) (i : D) :
    (∑ j, X (Sum.inr j) * tang i (tang j f)) =
      (1 - ∑ j : D, X (Sum.inr j) * X (Sum.inl j)) * tang i (rb f) - tang i f := by
  classical
  have sub (g k : Poly D) : tang i (g - k) = tang i g - tang i k := by
    simp only [tang, rb, db, map_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have d : tang i (rb f) = tang i f + ∑ j, X (Sum.inr j) * tang i (db j f) := by
    let T : Poly D →+ Poly D :=
      ⟨⟨tang i, by simp [tang, rb, db]⟩, tang_add i⟩
    have s (g : D → Poly D) : tang i (∑ j, g j) = ∑ j, tang i (g j) :=
      map_sum T g Finset.univ
    unfold rb
    rw [s]
    simp only [tang_mul, tang_Xbar, Finset.sum_add_distrib, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, mul_assoc, ← Finset.mul_sum]
    rfl
  have e (j : D) : tang i (tang j f) =
      tang i (db j f) - X (Sum.inl j) * tang i (rb f) := by
    change tang i (db j f - X (Sum.inl j) * rb f) = _
    rw [sub, tang_mul, tang_X, zero_mul, zero_add]
  simp only [e, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
    sub_mul, one_mul]
  rw [d]
  ring

theorem row_zero (f : Poly D) {z : D → ℂ} (h : star z ⬝ᵥ z = 1) :
    star z ⬝ᵥ (fun i => ev z (tang i f)) = 0 := by
  have e := congrArg (ev z) (row_expansion f)
  simp only [map_sum, map_mul, map_sub, map_one, ev, eval_X, Sum.elim_inl, Sum.elim_inr] at e
  unfold dotProduct at h
  rw [h, sub_self, zero_mul] at e
  exact e

theorem row_derivative (f : Poly D) (i : D) {z : D → ℂ} (h : star z ⬝ᵥ z = 1) :
    star z ⬝ᵥ (fun j => ev z (tang i (tang j f))) = - ev z (tang i f) := by
  have e := congrArg (ev z) (row_shift f i)
  simp only [map_sum, map_mul, map_sub, map_one, ev, eval_X, Sum.elim_inl, Sum.elim_inr] at e
  unfold dotProduct at h
  rw [h, sub_self, zero_mul, zero_sub] at e
  exact e

end SphereCalculus

#print axioms SphereCalculus.row_expansion
#print axioms SphereCalculus.row_shift
#print axioms SphereCalculus.row_zero
#print axioms SphereCalculus.row_derivative
