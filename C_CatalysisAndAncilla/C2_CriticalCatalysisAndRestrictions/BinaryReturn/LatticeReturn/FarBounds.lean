import LatticeReturn.Core

noncomputable section
namespace LatticeReturn.Far
open Real

variable (E : Step) (n : ℕ) (a : ℤ)

def shifted (b : ℝ) := exp (b/2) - exp (-|b|/2)
def residual :=
  ∑ w : Fin n → E.I, (∏ j, E.p (w j)) * shifted ((E.value w : ℝ) - a)

theorem tilt_word (t : ℝ) (w : Fin n → E.I) :
    ∏ j, E.prob t (w j) = (∏ j, E.p (w j)) * exp (t * (E.value w : ℝ) - n * E.G t) := by
  simp only [Step.prob,Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Step.value,Int.cast_sum,
    ← Finset.mul_sum,exp_sub,Real.exp_nat_mul,Step.G,exp_log (E.Z_pos _)]
  rw [mul_div_assoc]

theorem exponential_sum (t : ℝ) :
    ∑ w : Fin n → E.I, (∏ j, E.p (w j)) * exp (t * ((E.value w : ℝ) - a)) =
      exp (n * E.G t - t*a) := by
  have h : ∑ w : Fin n → E.I, ∏ j, E.prob t (w j) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => E.I) (fun _ i => E.prob t i)]
    simp [E.prob_sum]
  calc
    _ = (∑ w : Fin n → E.I, ∏ j, E.prob t (w j)) * exp (n * E.G t - t*a) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [tilt_word,mul_assoc,← exp_add]
      congr 2
      ring
    _ = _ := by rw [h,one_mul]

theorem single_mass (s : ℝ) (b : ℤ) (v : ℝ → ℝ) (hv : ∀ y, 0 ≤ v y) :
    E.mass s n b * exp (n * E.G s - s*b) * v ((b:ℝ)-a) ≤
      ∑ w : Fin n → E.I, (∏ j, E.p (w j)) * v ((E.value w : ℝ) - a) := by
  rw [Step.mass,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  split
  next e =>
    rw [tilt_word,e,mul_assoc (∏ j, E.p (w j)),← exp_add,sub_add_sub_cancel,sub_self,exp_zero,mul_one]
  next =>
    rw [zero_mul,zero_mul]
    exact mul_nonneg (Finset.prod_nonneg fun j _ => (E.pos (w j)).le) (hv _)

theorem W_upper {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    E.W n a ≤ exp (n * E.G t - t*a) := by
  rw [← exponential_sum]
  apply Finset.sum_le_sum
  intro w _
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (Finset.prod_nonneg fun j _ => (E.pos (w j)).le)
  let z := (E.value w : ℝ) - a
  have le : -|z| ≤ z := neg_abs_le _
  nlinarith [mul_le_mul_of_nonneg_left le ht.le,
    mul_le_mul_of_nonneg_right ht' (abs_nonneg z)]

theorem W_lower (s : ℝ) (b : ℤ) :
    E.mass s n b * exp (n * E.G s - s*b - |(b:ℝ)-a|/2) ≤ E.W n a := by
  rw [show (n:ℝ)*E.G s - s*b - |(b:ℝ)-a|/2 = (n:ℝ)*E.G s - s*b + -|(b:ℝ)-a|/2 by ring,
    exp_add,← mul_assoc]
  exact single_mass E n a s b (fun u => exp (-|u|/2)) (fun _ => (exp_pos _).le)

theorem residual_add :
    residual E n a + E.W n a = exp (n * E.G (1/2) - (1/2)*a) := by
  rw [residual,Step.W,← Finset.sum_add_distrib,← exponential_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add,shifted,sub_add_cancel]
  congr 2
  ring

theorem shifted_nonneg (u : ℝ) : 0 ≤ shifted u :=
  sub_nonneg.mpr (exp_le_exp.mpr (by linarith [neg_abs_le u]))

theorem residual_upper {t : ℝ} (ht : 1/2 < t) :
    residual E n a ≤ exp (n * E.G t - t*a) := by
  rw [← exponential_sum]
  apply Finset.sum_le_sum
  intro w _
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => (E.pos (w j)).le)
  unfold shifted
  rcases le_total 0 ((E.value w : ℝ) - a) with h|h
  · exact (sub_le_self _ (exp_pos _).le).trans
      (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht.le h]))
  rw [abs_of_nonpos h,neg_neg,sub_self]
  exact (exp_pos _).le

theorem residual_lower (s : ℝ) {b : ℤ} (hb : a+1 ≤ b) :
    (1 - exp (-1)) * E.mass s n b * exp (n * E.G s - s*b + ((b:ℝ)-a)/2) ≤ residual E n a := by
  have gap : 1 ≤ (b:ℝ) - a := by exact_mod_cast (show 1 ≤ b-a by omega)
  have pos : 0 ≤ E.mass s n b := by
    apply Finset.sum_nonneg
    intro w _
    split
    · exact Finset.prod_nonneg fun _ _ => (E.prob_pos _ _).le
    · exact le_rfl
  refine le_trans ?_ (single_mass E n a s b shifted shifted_nonneg)
  have low : (1-exp (-1)) * exp (((b:ℝ)-a)/2) ≤ shifted ((b:ℝ)-a) := by
    rw [shifted,abs_of_nonneg (by linarith : 0 ≤ (b:ℝ)-a),sub_mul,one_mul,← exp_add]
    exact sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
  rw [exp_add]
  convert mul_le_mul_of_nonneg_left low (mul_nonneg pos (exp_pos ((n:ℝ)*E.G s - s*b)).le) using 1
  ring

end LatticeReturn.Far
