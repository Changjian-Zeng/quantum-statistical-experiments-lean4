import ScoreQuotient

noncomputable section
namespace AngleScore
open Real Filter Topology AngleLocal AngleCircle AngleContact

def score (c s r u dh di dj v : ℝ) : ℂ :=
  (((dh-dj:ℝ):ℂ) * (Complex.log (leftArg c s (r*exp (-u)) (u*v)) -
    Complex.log ((c+s*r:ℝ):ℂ)) + (dj:ℂ) * (Complex.log (rightArg c s (r*exp (-u)) (u*v)) -
    Complex.log ((s-c*r:ℝ):ℂ)))/(u:ℂ) - (di:ℂ)*(-1+(v:ℂ)*Complex.I)

theorem left_edge (c s r u v : ℝ) : leftArg c s (r*exp (-u)) (u*v) = edge c (s*r) v u := by
  rw [leftArg,position,edge,E_exp]
  push_cast
  ring

theorem right_edge (c s r u v : ℝ) : rightArg c s (r*exp (-u)) (u*v) = edge s (-(c*r)) v u := by
  rw [rightArg,position,edge,E_exp]
  push_cast
  ring

theorem score_eq (c s r u dh di dj v : ℝ) :
    score c s r u dh di dj v =
      ((dh-dj:ℝ):ℂ)*quotient c (s*r) u v + (dj:ℂ)*quotient s (-(c*r)) u v -
        (di:ℂ)*Z v := by
  rw [score,left_edge,right_edge,quotient,quotient,path_zero,path_zero,← sub_eq_add_neg]
  unfold path Z
  ring

theorem score_measurable (c s r u dh di dj : ℝ) :
    Measurable (score c s r u dh di dj) := by
  have a : Continuous (fun v : ℝ => leftArg c s (r*exp (-u)) (u*v)) := by
    unfold leftArg position; fun_prop
  have b : Continuous (fun v : ℝ => rightArg c s (r*exp (-u)) (u*v)) := by
    unfold rightArg position; fun_prop
  have m := Complex.measurable_log.comp a.measurable
  have n := Complex.measurable_log.comp b.measurable
  unfold score
  exact (((measurable_const.mul (m.sub measurable_const)).add
    (measurable_const.mul (n.sub measurable_const))).div measurable_const).sub
    (show Measurable (fun v : ℝ => (di:ℂ)*(-1+(v:ℂ)*Complex.I)) by fun_prop)

variable {C S R : ℝ}

theorem left_min (h : Interior C S R) : 0 < min C (C+S*R) :=
  lt_min h.left h.plus

theorem right_min (h : Interior C S R) : 0 < min S (S+ -(C*R)) := by
  rw [← sub_eq_add_neg]
  exact lt_min h.right h.minus

end AngleScore