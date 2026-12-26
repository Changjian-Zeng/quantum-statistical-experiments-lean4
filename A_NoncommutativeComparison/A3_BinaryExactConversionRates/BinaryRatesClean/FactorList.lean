import PowerReading

noncomputable section
namespace SingleSign
open Polynomial Matrix QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

theorem finite_roots (E : Polynomial ℂ) :
    ∃ z : Fin E.natDegree → ℂ, E = C E.leadingCoeff * ∏ i, (X - C (z i)) := by
  let l := E.roots.toList
  have he : E.natDegree = l.length :=
    (IsAlgClosed.splits E).natDegree_eq_card_roots.trans (Multiset.length_toList E.roots).symm
  let e := finCongr he
  let f := fun x : ℂ => (X - C x : Polynomial ℂ)
  refine ⟨fun i => l.get (e i),?_⟩
  have u : (∏ i, f (l.get (e i))) = (E.roots.map f).prod := by
    rw [Fintype.prod_equiv e _ (fun j => f (l.get j)) (fun _ => rfl)]
    have a : (l : Multiset ℂ) = E.roots := Multiset.coe_toList _
    rw [← a,Multiset.map_coe,Multiset.prod_coe]
    have h : l.map f = List.ofFn (f ∘ l.get) :=
      (congrArg (List.map f) (List.ofFn_get l).symm).trans List.map_ofFn
    rw [h,List.prod_ofFn]
    rfl
  exact (IsAlgClosed.splits E).eq_prod_roots.trans (congrArg (fun p => C E.leadingCoeff * p) u.symm)

theorem normalized_factors (E : Polynomial ℂ) (he : E.coeff 0 = 1) :
    ∃ z : Fin E.natDegree → ℂ, (∀ i, z i ≠ 0) ∧ E = ∏ i, (1 + C (z i) * X) := by
  obtain ⟨u,h⟩ := finite_roots E
  have a := congrArg (eval 0) h
  rw [← coeff_zero_eq_eval_zero,he,eval_mul,eval_C,eval_prod] at a
  simp only [eval_sub,eval_X,eval_C,zero_sub] at a
  have b : (∏ i, -u i) ≠ 0 := by intro bad; rw [bad,mul_zero] at a; exact one_ne_zero a
  have d (i) : -u i ≠ 0 := (Finset.prod_ne_zero_iff.mp b) i (Finset.mem_univ _)
  refine ⟨fun i => (-u i)⁻¹,fun i => inv_ne_zero (d i),?_⟩
  have fact (i) : X - C (u i) = C (-u i) * (1 + C ((-u i)⁻¹) * X) := by
    rw [mul_add,mul_one,← mul_assoc,← map_mul,mul_inv_cancel₀ (d i),map_one,one_mul,map_neg]
    ring
  apply h.trans
  simp_rw [fact]
  rw [Finset.prod_mul_distrib,← mul_assoc,← map_prod,← map_mul,← a,map_one,one_mul]

end SingleSign
#print axioms SingleSign.finite_roots
#print axioms SingleSign.normalized_factors
