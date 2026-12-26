import QuantumDivergenceIdentification.Passage

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter Set Real

theorem half_finite : StrictMono (fun s : ℝ => H s (1/2) 1) := by
  let f : ℝ → ℝ := fun s => log (1-1/2+1/2*exp s)
  have h (s : ℝ) : HasDerivAt f ((1/2*exp s)/(1-1/2+1/2*exp s)) s := by
    simpa [f] using ((hasDerivAt_const s (1-1/2 : ℝ)).add
      ((Real.hasDerivAt_exp s).const_mul (1/2))).log (denom half_mem s).ne'
  have c : StrictConvexOn ℝ univ f := by
    apply StrictMono.strictConvexOn_univ_of_deriv (continuous_iff_continuousAt.mpr
      (fun s => (h s).continuousAt))
    intro x y hxy
    rw [(h x).deriv,(h y).deriv,div_lt_div_iff₀ (denom half_mem x) (denom half_mem y)]
    nlinarith [Real.exp_lt_exp.mpr hxy]
  have h0 : HasDerivAt f (1/2) 0 := by convert h 0 using 1; norm_num
  have e {s : ℝ} (hs : s ≠ 0) : H s (1/2) 1 = slope f 0 s := by
    rw [slope_def_field,show f 0 = 0 by norm_num [f]]
    simp [H,f,hs]
  intro x y hxy
  dsimp only
  by_cases hx : x = 0
  · subst x
    rw [e hxy.ne',show H (0:ℝ) (1/2) 1 = 1/2 by simp [H]]
    exact c.lt_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxy h0
  by_cases hy : y = 0
  · subst y
    rw [e hx,show H (0:ℝ) (1/2) 1 = 1/2 by simp [H],slope_comm]
    exact c.slope_lt_of_hasDerivAt (mem_univ _) (mem_univ _) hxy h0
  rw [e hx,e hy,slope_def_field,slope_def_field]
  exact c.secant_strict_mono (mem_univ _) (mem_univ _) (mem_univ _) hx hy hxy

theorem half_bounds (s : ℝ) : 0 < H s (1/2) 1 ∧ H s (1/2) 1 < 1 := by
  rcases lt_trichotomy s 0 with h|h|h
  · have l := Real.exp_lt_one_iff.mpr h
    have a := Real.log_lt_log (denom half_mem s) (show 1-1/2+1/2*exp s < 1 by linarith)
    have b := Real.log_lt_log (exp_pos s) (show exp s < 1-1/2+1/2*exp s by linarith)
    simp only [H,EReal.coe_ne_top,EReal.coe_ne_bot,EReal.coe_ne_zero.mpr h.ne,ite_false,
      EReal.toReal_coe,mul_one,lt_div_iff_of_neg h,div_lt_iff_of_neg h]
    rw [log_one] at a
    rw [log_exp] at b
    constructor <;> linarith
  · norm_num [H,h]
  have l := Real.one_lt_exp_iff.mpr h
  have a := Real.log_lt_log one_pos (show 1 < 1-1/2+1/2*exp s by linarith)
  have b := Real.log_lt_log (denom half_mem s) (show 1-1/2+1/2*exp s < exp s by linarith)
  simp only [H,EReal.coe_ne_top,EReal.coe_ne_bot,EReal.coe_ne_zero.mpr h.ne',ite_false,
    EReal.toReal_coe,mul_one,lt_div_iff₀ h,div_lt_iff₀ h]
  rw [log_one] at a
  rw [log_exp] at b
  constructor <;> linarith

theorem half_strict : StrictMono (fun s : EReal => H s (1/2) 1) := by
  intro x y h
  dsimp only
  cases x using EReal.rec <;> cases y using EReal.rec
  all_goals try solve | simp at h
  case coe.coe x y => exact half_finite (EReal.coe_lt_coe_iff.mp h)
  case bot.coe y =>
    rw [show H ⊥ (1/2) 1 = 0 by norm_num [H]]
    exact (half_bounds y).1
  case coe.top x =>
    rw [show H ⊤ (1/2) 1 = 1 by norm_num [H]]
    exact (half_bounds x).2
  norm_num [H]

variable {X : Type*} {S : System X} {P : Set (X → ℝ)} {F : ℝ → X → X → X}

theorem half_determines (a : Tests S P) {k l : spectrum S P} {s t : EReal}
    (h : FlagLaw S F k.val s) (g : FlagLaw S F l.val t)
    (e : k.val (F (1/2) S.ref S.unit) = l.val (F (1/2) S.ref S.unit)) : s = t := by
  rw [h.single _ _ half_mem,g.single _ _ half_mem,(a.laws k).2,(a.laws l).2] at e
  exact half_strict.injective e

end QuantumDivergenceIdentification
