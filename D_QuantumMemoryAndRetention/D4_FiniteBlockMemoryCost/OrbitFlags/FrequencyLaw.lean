import MeasuredEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace LieMemory
open Real
variable {α β : Type} [Fintype α] [Fintype β] {m : ℕ}

theorem linear_exp_bound {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) :
    exp (t*x) ≤ cosh t + x * ((exp t - exp (-t))/2) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1+x)/2 by linarith) (show 0 ≤ (1-x)/2 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1+x)/2*t + (1-x)/2*(-t) = t*x by ring] at h
  exact h.trans_eq (by rw [cosh_eq]; ring)

theorem moment_bound {P W : α → ℝ} (hp : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1)
    (bd : ∀ i, |W i| ≤ 1) (center : ∑ i, P i * W i = 0) (t : ℝ) :
    ∑ i, P i * exp (t * W i) ≤ exp (t^2/2) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (linear_exp_bound (bd i) t) (hp i))).trans ?_
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,p1,center,
    zero_mul,one_mul,add_zero]
  exact cosh_le_exp_half_sq t

def productLaw (m : ℕ) (P : α → ℝ) (w : Fin m → α) := ∏ i, P (w i)

theorem product_total {P : α → ℝ} (p1 : ∑ i, P i = 1) :
    ∑ w, productLaw m P w = 1 := by
  unfold productLaw
  rw [← Fintype.prod_sum]
  simp [p1]

omit [Fintype α] in
theorem product_nonnegative {P : α → ℝ} (hp : ∀ i, 0 ≤ P i) (w : Fin m → α) :
    0 ≤ productLaw m P w :=
  Finset.prod_nonneg fun i _ => hp (w i)

theorem product_moment {P W : α → ℝ} (hp : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1)
    (bd : ∀ i, |W i| ≤ 1) (center : ∑ i, P i * W i = 0) (t : ℝ) :
    ∑ w : Fin m → α, productLaw m P w * exp (t * ∑ i, W (w i)) ≤ exp (m*(t^2/2)) := by
  unfold productLaw
  simp_rw [Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : α) => P x * exp (t * W x))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (exp_pos _).le)
    (moment_bound hp p1 bd center t) _

theorem frequency_tail {P : α → ℝ} (hp : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1)
    {W : β → α → ℝ} (bd : ∀ j i, |W j i| ≤ 1)
    (center : ∀ j, ∑ i, P i * W j i = 0) {r : ℝ} (hr : 0 ≤ r)
    (s : Set (Fin m → α)) (bad : ∀ w ∈ s, ∃ j, m*r ≤ ∑ i, W j (w i)) :
    predMass s (productLaw m P) ≤ Fintype.card β * exp (-(m*r^2/2)) := by
  have a (w : Fin m → α) :
      s.indicator (productLaw m P) w * exp (r*(m*r)) ≤
      ∑ j, productLaw m P w * exp (r * ∑ i, W j (w i)) := by
    have b (j : β) : 0 ≤ productLaw m P w * exp (r * ∑ i, W j (w i)) :=
      mul_nonneg (product_nonnegative hp _) (exp_pos _).le
    by_cases h : w ∈ s
    · obtain ⟨j,hj⟩ := bad w h
      rw [Set.indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hr)) (product_nonnegative hp _)).trans
        (Finset.single_le_sum (fun j _ => b j) (Finset.mem_univ j))
    rw [Set.indicator_of_notMem h,zero_mul]
    exact Finset.sum_nonneg (fun j _ => b j)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun w _ => a w)
  rw [← Finset.sum_mul,Finset.sum_comm] at b
  apply (mul_le_mul_iff_left₀ (exp_pos (r*(m*r)))).mp
  refine b.trans ((Finset.sum_le_sum (fun j _ =>
    product_moment (m := m) hp p1 (bd j) (center j) r)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc,← exp_add]
  ring_nf

end LieMemory
