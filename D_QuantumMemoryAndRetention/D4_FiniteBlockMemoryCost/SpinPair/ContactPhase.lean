import ContactFactors

noncomputable section
namespace AngleContact
open Real Filter Topology

def phase (c s x y l : ℝ) := (1-y)*log (c+s*exp l) + y*log (s-c*exp l) - x*l

variable {c s l : ℝ}

theorem interior_near (h : Interior c s (exp l)) : ∀ᶠ z in 𝓝 l, Interior c s (exp z) := by
  have a : ContinuousAt (fun t => c * exp t) l := by fun_prop
  filter_upwards [a.tendsto.eventually_lt_const h.inside] with z hz
  exact ⟨h.left,h.right,h.unit,exp_pos _,hz⟩

theorem alpha_deriv (h : Interior c s (exp l)) :
    HasDerivAt (fun z => alpha c s (exp z)) (P c s (exp l)) l := by
  have e := (Real.hasDerivAt_exp l).const_mul s
  rw [P_eq h]
  convert! e.div (e.const_add c) h.plus.ne' using 1
  ring

theorem beta_deriv (h : Interior c s (exp l)) :
    HasDerivAt (fun z => beta c s (exp z)) (Q c s (exp l)) l := by
  have e := (Real.hasDerivAt_exp l).const_mul c
  rw [Q_eq h]
  convert! e.div (e.const_sub s) h.minus.ne' using 1
  ring

theorem P_deriv (h : Interior c s (exp l)) :
    HasDerivAt (fun z => P c s (exp z)) (P c s (exp l) * (1-2*alpha c s (exp l))) l := by
  have a := alpha_deriv h
  convert! a.mul (a.const_sub 1) using 1
  ring

theorem Q_deriv (h : Interior c s (exp l)) :
    HasDerivAt (fun z => Q c s (exp z)) (Q c s (exp l) * (1+2*beta c s (exp l))) l := by
  have a := beta_deriv h
  convert! a.mul (a.const_add 1) using 1
  ring

theorem phase_first (h : Interior c s (exp l)) (x y : ℝ) :
    HasDerivAt (phase c s x y) (d₁ c s x y (exp l)) l := by
  have a := (((Real.hasDerivAt_exp l).const_mul s).const_add c).log h.plus.ne'
  have b := (((Real.hasDerivAt_exp l).const_mul c).const_sub s).log h.minus.ne'
  convert! (((a.const_mul (1-y)).add (b.const_mul y)).sub ((hasDerivAt_id' l).const_mul x)) using 1
  unfold d₁ alpha beta
  ring

theorem phase_second (h : Interior c s (exp l)) (x y : ℝ) :
    HasDerivAt (deriv (phase c s x y)) (d₂ c s y (exp l)) l := by
  have ht : HasDerivAt (fun z => d₁ c s x y (exp z)) (d₂ c s y (exp l)) l :=
    (((alpha_deriv h).const_mul (1-y)).sub ((beta_deriv h).const_mul y)).sub_const x
  apply ht.congr_of_eventuallyEq
  filter_upwards [interior_near h] with t ht'
  exact (phase_first ht' x y).deriv

theorem phase_third (h : Interior c s (exp l)) (x y : ℝ) :
    HasDerivAt (deriv (deriv (phase c s x y))) (d₃ c s y (exp l)) l := by
  have ht : HasDerivAt (fun z => d₂ c s y (exp z)) (d₃ c s y (exp l)) l := by
    convert! ((P_deriv h).const_mul (1-y)).sub ((Q_deriv h).const_mul y) using 1
    unfold d₃
    ring
  apply ht.congr_of_eventuallyEq
  filter_upwards [interior_near h] with t ht'
  exact (phase_second ht' x y).deriv

end AngleContact