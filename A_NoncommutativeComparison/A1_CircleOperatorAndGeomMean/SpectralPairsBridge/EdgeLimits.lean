import TailBounds
noncomputable section
namespace SpectralPairs
open Filter Topology
open scoped ComplexOrder
variable {a b c : ℂ} {t r : ℝ}

theorem first_contra (p : Admissible a b c) (h : a^2 = a+b-1)
    (q : (c+b-1)^2 = c*lastForm c b a) : False := by
  have n : a ≠ 1 := by
    intro e
    apply p.ab e
    rw [e] at h
    linear_combination -h
  have z : 0 < c+a^2 := add_pos_of_pos_of_nonneg
    (Complex.pos_iff.mpr ⟨p.hc,p.realC.symm⟩)
    (pow_nonneg (show 0 < a from Complex.pos_iff.mpr ⟨p.ha,p.realA.symm⟩).le _)
  unfold lastForm at q
  have f : (a-1)^2*(c+a^2) = 0 := by
    linear_combination q + (c+b-1+a^2-a)*h
  exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr n)) z.ne') f

theorem no_outer (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    (p : Admissible a b c) (s : 0 ≤ (a-1)*(b-1)) (e : ZeroLine a b c t r (t*r)) : False := by
  have rev := e.reverse ht hr (mul_pos ht hr)
  rw [mul_comm t r] at rev
  have h := (mul_eq_zero.mp (outer_limit ht lt hr lr e)).resolve_left (pos_nz p.hg)
  have q := (mul_eq_zero.mp (outer_limit hr lr ht lt rev)).resolve_left (pos_nz p.reverse.hg)
  unfold lastForm at h q
  have m : (a-c)*(a+b+c-1) = 0 := by linear_combination h-q
  have n : a+b+c-1 ≠ 0 := by
    apply pos_nz
    rw [show a+b+c-1 = a+b-1+c by ring, Complex.add_re]
    exact add_pos p.hd p.hc
  have ac := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right n)
  subst c
  have g : (a-1)*(a+b-2) = 0 := by linear_combination h
  have ne : a ≠ 1 := fun t => p.ac t t
  have z := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr ne)
  have le : (a-1)^2 ≤ 0 := by
    rw [show (a-1)^2 = -((a-1)*(b-1)) by linear_combination (a-1)*z]
    exact neg_nonpos.mpr s
  have q0 := (Complex.nonneg_iff.mp (neg_nonneg.mpr le)).1
  simp [pow_two,Complex.mul_re,p.realA] at q0
  have u : a.re = 1 := by nlinarith
  exact ne (Complex.ext u p.realA)

theorem no_first (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    (ne : t ≠ r) (p : Admissible a b c) (e : ZeroLine a b c t r t) : False :=
  first_contra p (first_end ht lt hr lr ne p e)
    (last_end hr lr ht lt ne.symm p.reverse (e.reverse ht hr ht))

theorem equal_edge (ht : 0 < t) (lt : t < 1) (e : ZeroLine a b c t t t) :
    a^2 = a+b-1 ∨ (a+b-1)^2 = a*lastForm a b c := by
  have g := leading ht lt ht lt (fun i => pow_ne_zero i (Complex.ofReal_ne_zero.mpr ht.ne'))
    (powers_id ht) (powers_id ht) e
  simpa only [one_mul, mul_eq_zero,sub_eq_zero] using g

theorem eq_values (ht : 0 < t) (lt : t < 1) (e : ZeroLine a b c t t t) (u : ℂ) :
    lineGap a b c u u u = 0 := by
  let P : Polynomial ℂ :=
    let z := Polynomial.X
    let x := (1+z)^2
    let T := Polynomial.C a+Polynomial.C b*z+Polynomial.C c*z*z
    let S := z*(Polynomial.C (a+b-1)+Polynomial.C (a+c-1)*z+Polynomial.C (b+c-1)*z*z)
    let D := z^2*z*Polynomial.C (lastForm a b c)
    z^3*(T*S-D)^2 + x*z^2*(T*S*D-T^3*D-S^3-3*D^2)+x^2*z*(T*S*D+3*D^2)-x^3*D^2
  have f (z) : Polynomial.eval z P = lineGap a b c z z z := by
    simp [P,lineGap,discr,firstForm,nextForm]
  have inj : Function.Injective (fun j : ℕ => (t:ℂ)^j) := by
    intro i j h
    apply (pow_right_strictAnti₀ ht lt).injective
    simpa [← Complex.ofReal_pow] using h
  have eq : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨j,rfl⟩
    change Polynomial.eval _ P = Polynomial.eval _ 0
    rw [f, e j,Polynomial.eval_zero]
  rw [← f,eq,Polynomial.eval_zero]

end SpectralPairs
