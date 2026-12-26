import PositiveCharacters.Base

noncomputable section
namespace PositiveCharacters

open Real

variable {T : Type*} [Fintype T] {F : (T → ℝ) → ℝ} {w : T → ℝ}

def Formula (F : (T → ℝ) → ℝ) (w : T → ℝ) : Prop :=
  ∀ x, Strict x → F x = ∏ i, (x i) ^ w i ∧ log (F x) = ∑ i, w i * log (x i)

omit [Fintype T] in
theorem axis_mul (i : T) (a b : ℝ) :
    axis i (a*b) = axis i a * axis i b := by
  ext j
  by_cases e : j = i
  · simp [e]
  simp [axis_ne e]

omit [Fintype T] in
theorem strict_prod {x y : T → ℝ} (hx : Strict x) (hy : Strict y) : Strict (x*y) :=
  fun i => mul_pos (hx i) (hy i)

omit [Fintype T] in
theorem finite_factor (h : Character F) (x : T → ℝ) (hx : Strict x) (s : Finset T) :
    Strict (∏ i ∈ s, axis i (x i)) ∧
      F (∏ i ∈ s, axis i (x i)) = ∏ i ∈ s, F (axis i (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨strict_one, h.one⟩
  | insert i s hi ih =>
    have p := axis_pos i (hx i)
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact ⟨strict_prod p ih.1, by rw [h.mul _ p _ ih.1,ih.2]⟩

theorem factorization (h : Character F)
    (coord : ∀ i, ∀ a : ℝ, 0 < a → F (axis i a) = a ^ w i) : Formula F w := by
  classical
  intro x hx
  have eq : (∏ i, axis i (x i)) = x := by
    ext j
    rw [Finset.prod_apply,Finset.prod_eq_single j]
    · exact axis_same j (x j)
    · exact fun i _ ne => axis_ne (Ne.symm ne) _
    simp
  have f := (finite_factor h x hx Finset.univ).2
  rw [eq] at f
  have rep : F x = ∏ i, x i ^ w i :=
    f.trans (Finset.prod_congr rfl fun i _ => coord i _ (hx i))
  refine ⟨rep,?_⟩
  rw [rep,Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hx i) (w i)).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (hx i) _

theorem log_constant (rep : Formula F w) :
    log (F (exp 1 • (1 : T → ℝ))) = ∑ i, w i := by
  have p : Strict (exp 1 • (1 : T → ℝ)) :=
    fun i => by simp [exp_pos]
  simpa using (rep _ p).2

theorem sum_one (h : Character F) (d : DegreeOne F) (rep : Formula F w) :
    ∑ i, w i = 1 := by
  rw [← log_constant rep,d _ (exp_pos 1) _ strict_one,h.one,mul_one,log_exp]

theorem sum_zero (h : Character F) (d : DegreeZero F) (rep : Formula F w) :
    ∑ i, w i = 0 := by
  rw [← log_constant rep,d _ (exp_pos 1) _ strict_one,h.one,log_one]

omit [Fintype T] in
theorem super_sign (h : Character F) (d : DegreeOne F) (sup : Super F)
    (coord : ∀ i, ∀ a : ℝ, 0 < a → F (axis i a) = a ^ w i) (i : T) : 0 ≤ w i := by
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  let x := axis i (exp 1)
  have gt : 1 ≤ F x := by
    by_contra! bad
    let a := (F x + 1)/2
    have pos := h.pos _ (axis_pos i (exp_pos 1))
    have hp : 0 < F x := pos
    have pa : 0 < a := by unfold a; linarith
    have la : a < 1 := by unfold a; linarith
    have st : Strict (a • (1 : T → ℝ)) := fun j => by simpa using pa
    have diff : Strict (x - a • (1 : T → ℝ)) := by
      intro j
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      apply sub_pos.mpr
      by_cases e : j = i
      · simp only [x,e,axis_same]
        linarith
      simpa only [x,axis_ne e] using la
    have l := sup _ diff _ st
    rw [sub_add_cancel,d _ pa _ strict_one,h.one,mul_one] at l
    have r := h.pos _ diff
    unfold a at l r
    linarith
  have ln := Real.log_nonneg gt
  rw [show x = axis i (exp 1) from rfl,coord _ _ (exp_pos 1),Real.log_rpow (exp_pos 1),
    log_exp,mul_one] at ln
  exact ln

end PositiveCharacters
