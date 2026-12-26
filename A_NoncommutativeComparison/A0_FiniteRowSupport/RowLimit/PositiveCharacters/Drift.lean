import PositiveCharacters.Forms

noncomputable section
namespace PositiveCharacters
open Real

variable {T : Type*} {D : (T → ℝ) → ℝ} {i : T}

def Leibniz (D : (T → ℝ) → ℝ) (i : T) :=
  ∀ x, Strict x → ∀ y, Strict y → D (x*y) = x i * D y + y i * D x

def density (D : (T → ℝ) → ℝ) (i : T) (x : T → ℝ) := exp (D x / x i)

theorem drift_one (h : Leibniz D i) : D 1 = 0 := by
  have e := h _ strict_one _ strict_one
  rw [one_mul,Pi.one_apply,one_mul] at e
  linarith

theorem drift_character (h : Leibniz D i) : Character (density D i) := by
  refine ⟨fun _ _ => exp_pos _,by simp [density,drift_one h],?_⟩
  intro x hx y hy
  simp only [density,← exp_add,h x hx y hy,Pi.mul_apply]
  congr 1
  have a := (hx i).ne'
  have b := (hy i).ne'
  field_simp
  ring

theorem drift_power (h : Leibniz D i) (d : DegreeOne D) (s : Sub D) (j : T) :
    ∃ a : ℝ, ∀ x : ℝ, 0 < x → density D i (axis j x) = x ^ a := by
  have f := drift_character h
  refine scalar_power (fun x => density D i (axis j x)) (fun _ hx => f.pos _ (axis_pos _ hx))
    (fun _ hx _ hy => by rw [axis_mul,f.mul _ (axis_pos _ hx) _ (axis_pos _ hy)]) ?_
  let M := max 0 (D (axis j 3))
  have m0 : 0 ≤ M := le_max_left _ _
  refine ⟨exp M,?_⟩
  rintro x ⟨hx,hy⟩
  have lb : 1 ≤ axis j x i := by
    by_cases e : i = j
    · rwa [e,axis_same]
    rw [axis_ne e]
  refine exp_le_exp.mpr ((div_le_iff₀ (zero_lt_one.trans_le lb)).mpr ?_)
  refine le_trans ?_ (le_mul_of_one_le_right m0 lb)
  rcases hx.eq_or_lt with rfl | hx
  · rw [axis_one,drift_one h]
    exact m0
  have ha : 0 < (3-x)/2 := by linarith
  have hb : 0 < (x-1)/2 := by linarith
  have c := axis_pos j (show (0:ℝ) < 3 by norm_num)
  rw [bound_axis_split]
  refine (s _ (bound_scale ha strict_one) _ (bound_scale hb c)).trans ?_
  rw [d _ ha _ strict_one,d _ hb _ c,drift_one h,mul_zero,zero_add]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le).trans
    (mul_le_of_le_one_left m0 (by linarith))

theorem drift_sign (h : Leibniz D i) (d : DegreeOne D) (s : Sub D)
    {j : T} (ne : j ≠ i) {a : ℝ}
    (coord : ∀ x : ℝ, 0 < x → density D i (axis j x) = x ^ a) : a ≤ 0 := by
  have eq (x : ℝ) (hx : 0 < x) : D (axis j x) = a * log x := by
    have v := congrArg log (coord x hx)
    rwa [density,log_exp,axis_ne ne.symm,div_one,log_rpow hx] at v
  have e : (1 : T → ℝ) + axis j 3 = (2:ℝ) • axis j 2 := by
    funext k
    by_cases g : k = j
    · norm_num [g]
    norm_num [axis_ne g]
  have u := s _ strict_one _ (axis_pos j (by norm_num : (0:ℝ) < 3))
  rw [e,d _ (by norm_num) _ (axis_pos _ (by norm_num)),drift_one h,
    eq 2 (by norm_num), eq 3 (by norm_num)] at u
  have v : log 3 < log (2*2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num)] at v
  by_contra! pos
  linarith only [u,mul_lt_mul_of_pos_left v pos]

/-- Real homogeneity removes the scalar term. Only the centered product law on
the strictly positive cone is required. -/
theorem drift_form [Fintype T] (h : Leibniz D i) (d : DegreeOne D) (s : Sub D) :
    ∃ v : T → ℝ, (∀ j, 0 ≤ v j) ∧ v i = 0 ∧
      ∀ x, Strict x → D x = x i * ∑ j, v j * (log (x i) - log (x j)) := by
  choose w hw using drift_power h d s
  have rep := factorization (drift_character h) hw
  have scal : DegreeZero (density D i) := by
    intro a ha x hx
    simp only [density,d a ha x hx,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne']
  have ws := sum_zero (drift_character h) scal rep
  classical
  let v := fun j => if j = i then 0 else -w j
  refine ⟨v,?_,by simp [v],?_⟩
  · intro j
    by_cases ne : j = i
    · simp [v,ne]
    simpa only [v,ite_eq_right ne,neg_nonneg] using drift_sign h d s ne (hw j)
  intro x hx
  have e := (rep x hx).2
  rw [density,log_exp] at e
  have b : (∑ j, v j * (log (x i) - log (x j))) =
      ∑ j, (w j * log (x j) - w j * log (x i)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases ne : j = i
    · simp [ne]
    simp only [v,ite_eq_right ne]
    ring
  rw [b,Finset.sum_sub_distrib,← Finset.sum_mul,ws,zero_mul,sub_zero,← e,
    mul_div_cancel₀ _ (hx i).ne']

end PositiveCharacters
