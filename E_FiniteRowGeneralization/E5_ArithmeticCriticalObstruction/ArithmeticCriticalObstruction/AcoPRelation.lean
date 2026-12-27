import Mathlib

namespace ArithmeticCriticalObstruction
open Finset

open Polynomial Filter
variable {A : Type} [CommRing A]

theorem stable_zero_poly (f : A →+* ℝ) (g : ℕ → A →+* ℝ)
    (h0 : ∀ a, f a = 0 → ∀ᶠ n in atTop, g n a = 0)
    (q : Polynomial A) (hq : q.map f = 0) :
    ∀ᶠ n in atTop, q.map (g n) = 0 := by
  have he : ∀ᶠ n in atTop, ∀ i ∈ (q.support : Set ℕ), g n (q.coeff i) = 0 := by
    refine (eventually_all_finite q.support.finite_toSet).mpr ?_
    intro i _
    apply h0
    rw [← Polynomial.coeff_map,hq,coeff_zero]
  filter_upwards [he] with n hn
  ext i
  rw [Polynomial.coeff_map,coeff_zero]
  by_cases hi : i ∈ q.support
  · exact hn i hi
  rw [notMem_support_iff.mp hi,map_zero]

theorem simple_degree {p : Polynomial ℝ} {y : ℝ} (hp : p ≠ 0) (he : p.eval y = 0) :
    p.natDegree ≠ 0 := by
  intro hz
  have hc := eq_C_of_natDegree_eq_zero hz
  rw [hc,eval_C] at he
  exact hp (hc.trans (by rw [he,map_zero]))

theorem cancel_lead_degree (p q : Polynomial A)
    (hle : p.natDegree ≤ q.natDegree) (hq : 0 < q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * (X^(q.natDegree-p.natDegree) * p)).natDegree <
      q.natDegree := by
  let r := C p.leadingCoeff * q - C q.leadingCoeff * (X^(q.natDegree-p.natDegree) * p)
  have hd : r.natDegree ≤ q.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    exact (Nat.add_le_add_right (natDegree_X_pow_le _) _).trans (Nat.sub_add_cancel hle).le
  have he : r.coeff q.natDegree = 0 := by
    unfold r
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (Nat.sub_le _ _),
      Nat.sub_sub_self hle,coeff_natDegree,coeff_natDegree,mul_comm,sub_self]
  refine lt_of_le_of_ne hd ?_
  intro h
  change r.natDegree = q.natDegree at h
  rw [← h,coeff_natDegree,leadingCoeff_eq_zero] at he
  rw [he,natDegree_zero] at h
  omega

theorem simple_relation (f : A →+* ℝ) (g : ℕ → A →+* ℝ)
    (h : ∀ a, Tendsto (fun n => g n a) atTop (nhds (f a)))
    (h0 : ∀ a, f a = 0 → ∀ᶠ n in atTop, g n a = 0) (y : ℝ) :
    ∃ p : Polynomial A, (p.map f).eval y = 0 ∧
      ((p.map f).derivative.eval y ≠ 0 ∨ p = 0) ∧
      ∀ z : ℕ → ℝ, (∀ᶠ n in atTop, (p.map (g n)).eval (z n) = 0) →
      ∀ q : Polynomial A, (q.map f).eval y = 0 →
        ∀ᶠ n in atTop, (q.map (g n)).eval (z n) = 0 := by
  classical
  let T (k : ℕ) := ∃ p : Polynomial A, p.natDegree = k ∧ p.map f ≠ 0 ∧ (p.map f).eval y = 0
  by_cases ht : ∃ k, T k
  · obtain ⟨p,hd,hp,he⟩ := Nat.find_spec ht
    have hmin (q : Polynomial A) (hn : q.map f ≠ 0) (heq : (q.map f).eval y = 0) :
        p.natDegree ≤ q.natDegree :=
      hd.le.trans (Nat.find_min' ht ⟨q,rfl,hn,heq⟩)
    have hd' := simple_degree hp he
    have hd0 : p.natDegree ≠ 0 :=
      (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hd') Polynomial.natDegree_map_le).ne'
    have hc : f p.leadingCoeff ≠ 0 := by
      intro hc
      have he' := congrArg (Polynomial.map f) p.eraseLead_add_C_mul_X_pow
      rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hc,map_zero,
        zero_mul,add_zero] at he'
      have hl := hmin p.eraseLead (he'.symm ▸ hp) (by rwa [he'])
      have hu := p.eraseLead_natDegree_le
      omega
    refine ⟨p,he,Or.inl ?_,?_⟩
    · intro hy
      have hn := derivative_ne_zero.mpr hd'
      rw [derivative_map] at hn hy
      exact (natDegree_derivative_lt hd0).not_ge (hmin _ hn hy)
    intro z hz q
    induction q using (measure (fun q : Polynomial A => q.natDegree)).wf.induction with
    | h q ih =>
      intro hy
      by_cases hn : q.map f = 0
      · filter_upwards [stable_zero_poly f g h0 q hn] with n hq
        rw [hq,eval_zero]
      have hle := hmin q hn hy
      have hk := (Nat.pos_of_ne_zero hd0).trans_le hle
      have hr := ih _ (cancel_lead_degree p q hle hk) (by
        simp only [Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,he,hy,mul_zero,sub_zero])
      filter_upwards [hz,hr,(h _).eventually_ne hc] with n hn' hr' hc'
      simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,eval_sub,eval_mul,eval_C,
        hn',mul_zero,sub_zero] at hr'
      exact (mul_eq_zero.mp hr').resolve_left hc'
  refine ⟨0,by simp,Or.inr rfl,?_⟩
  intro z _ q he
  have hq : q.map f = 0 := by
    by_contra hq
    exact ht ⟨_,q,rfl,hq,he⟩
  filter_upwards [stable_zero_poly f g h0 q hq] with n hn
  rw [hn,eval_zero]

end ArithmeticCriticalObstruction
