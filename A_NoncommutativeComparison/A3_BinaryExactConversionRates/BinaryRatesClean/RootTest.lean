import PowerReading
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace SingleSign
open Polynomial

variable {D : Type} [Fintype D] {z : D → ℂ}

theorem root_samples (z : D → ℂ) (v : ℂ → ℂ) :
    ∃ p : Polynomial ℂ, ∀ i, p.eval (z i) = v (z i) ∧ p.eval (star (z i)) = v (star (z i)) := by
  classical
  let S := Finset.univ.image z ∪ Finset.univ.image (fun i => star (z i))
  refine ⟨Lagrange.interpolate S id v,?_⟩
  have a {t : ℂ} (ht : t ∈ S) :
      (Lagrange.interpolate S id v).eval t = v t :=
    Lagrange.eval_interpolate_at_node v Function.injective_id.injOn ht
  intro i
  exact ⟨a (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    a (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

theorem root_form
    (h : ∀ p : Polynomial ℂ, 0 ≤ (∑ i, z i * star (p.eval (star (z i))) * p.eval (z i)).re)
    (v : ℂ → ℂ) : 0 ≤ ∑ i, (z i * star (v (star (z i))) * v (z i)).re := by
  obtain ⟨p,he⟩ := root_samples z v
  simpa only [Complex.re_sum,fun i => (he i).1,fun i => (he i).2] using h p

theorem root_real (nz : ∀ i, z i ≠ 0)
    (h : ∀ p : Polynomial ℂ, 0 ≤ (∑ i, z i * star (p.eval (star (z i))) * p.eval (z i)).re)
    (i : D) : star (z i) = z i := by
  classical
  by_contra hn
  let a := z i
  let v := fun t : ℂ => if t = a then -star a else if t = star a then 1 else 0
  have va : v a = -star a := ite_eq_left rfl
  have vb : v (star a) = 1 := by
    change star a ≠ a at hn
    unfold v
    rw [ite_eq_right hn,ite_eq_left rfl]
  have neg : (-Complex.normSq a) < 0 := neg_neg_of_pos (Complex.normSq_pos.mpr (nz i))
  have l : (a * star (v (star a)) * v a).re < 0 := by
    rw [vb,va,star_one,mul_one,mul_neg,Complex.star_def,Complex.mul_conj,
      Complex.neg_re,Complex.ofReal_re]
    exact neg
  have r : (star a * star (v (star (star a))) * v (star a)).re < 0 := by
    rw [star_star,va,vb,star_neg,star_star,mul_one,mul_neg,mul_comm,Complex.star_def,
      Complex.mul_conj,Complex.neg_re,Complex.ofReal_re]
    exact neg
  apply (root_form h v).not_gt
  refine Finset.sum_neg' ?_ ⟨i,Finset.mem_univ i,l⟩
  intro j _
  by_cases e : z j = a
  · rw [e]
    exact l.le
  by_cases b : z j = star a
  · rw [b]
    exact r.le
  have zero : v (z j) = 0 := by simp only [v,ite_eq_right e,ite_eq_right b]
  rw [zero,mul_zero,Complex.zero_re]

theorem parameters_pos (nz : ∀ i, z i ≠ 0)
    (h : ∀ p : Polynomial ℂ, 0 ≤ (∑ i, z i * star (p.eval (star (z i))) * p.eval (z i)).re) :
    ∀ i, ∃ x : ℝ, 0 < x ∧ z i = (x : ℂ) := by
  classical
  intro i
  have hi := root_real nz h i
  obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp (show star (z i) = z i from hi)
  have xn : x ≠ 0 := Complex.ofReal_ne_zero.mp (hx ▸ nz i)
  refine ⟨x,lt_of_le_of_ne ?_ xn.symm,hx⟩
  by_contra! neg
  let v : ℂ → ℂ := fun t => if t = z i then 1 else 0
  have l : (z i * star (v (star (z i))) * v (z i)).re < 0 := by
    rw [hi,show v (z i) = 1 from ite_eq_left rfl,star_one,mul_one,mul_one,hx,Complex.ofReal_re]
    exact neg
  apply (root_form h v).not_gt
  refine Finset.sum_neg' ?_ ⟨i,Finset.mem_univ i,l⟩
  intro j _
  by_cases e : z j = z i
  · rw [e]
    exact l.le
  rw [show v (z j) = 0 from ite_eq_right e,mul_zero,Complex.zero_re]

end SingleSign

#print axioms SingleSign.root_samples
#print axioms SingleSign.root_form
#print axioms SingleSign.root_real
#print axioms SingleSign.parameters_pos
