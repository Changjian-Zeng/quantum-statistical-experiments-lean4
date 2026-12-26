import UniqueNegative

noncomputable section
namespace SingleSign
open Real JointGrid
set_option maxHeartbeats 1600000

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

def firstLine (w : L → ℝ) (n : ℝ) (i : L) : ℝ :=
  (if 0 < w i then log 2 else 0) / w i - n / w i

def lastLine [DecidableEq L] (w : L → ℝ) (j : L) (t : ℝ) (i : L) : ℝ :=
  if i = j then t else log 2 / w i

variable [Fintype L] [DecidableEq L]

theorem first_log (hw : OpenPowers w) (r : Reading w f) (n : ℝ) :
    logLine hw r (firstLine w n) =
      logLine hw r (firstLine w 0) - n * (∑ i, coeff w f i / w i) := by
  rw [log_expansion, log_expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [firstLine, zero_div, sub_zero]
  ring

theorem last_log (hw : OpenPowers w) (r : Reading w f) (j : L) (t : ℝ) :
    logLine hw r (lastLine w j t) =
      logLine hw r (lastLine w j 0) + t * coeff w f j := by
  have eq : lastLine w j t = lastLine w j 0 + Pi.single j t := by
    funext i
    by_cases e : i = j
    · subst i
      simp [lastLine]
    simp [lastLine, e, Pi.single_eq_of_ne]
  rw [eq, map_add, single_log]

theorem conditional_slope (hw : OpenPowers w) (r : Reading w f) {j : L}
    (pj : 0 < coeff w f j)
    (h : ∀ n : ℝ, 0 ≤ n → ∀ t : ℝ, Across w (Packet.one L).val
      (((lineTest w (firstLine w n)).sum (lineTest w (lastLine w j t))).val)) :
    (∑ i, coeff w f i / w i) ≤ 0 := by
  let A := logLine hw r (firstLine w 0)
  let B := logLine hw r (lastLine w j 0)
  let S := ∑ i, coeff w f i / w i
  have bound (n : ℝ) (hn : 0 ≤ n) : 0 ≤ A - n*S := by
    apply exp_barrier (B := B) pj
    intro t
    have e := r.mono (h n hn t)
    rw [r.one, r.add, line_formula hw r, line_formula hw r,
      ← log_expansion hw r, ← log_expansion hw r, first_log, last_log] at e
    exact e
  change S ≤ 0
  by_contra! hs
  have ha : 0 ≤ A := by simpa only [zero_mul, sub_zero] using bound 0 le_rfl
  have test := bound (A/S + 1) (by positivity)
  rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at test
  linarith

end SingleSign
#print axioms SingleSign.firstLine
#print axioms SingleSign.lastLine
#print axioms SingleSign.first_log
#print axioms SingleSign.last_log
#print axioms SingleSign.conditional_slope
