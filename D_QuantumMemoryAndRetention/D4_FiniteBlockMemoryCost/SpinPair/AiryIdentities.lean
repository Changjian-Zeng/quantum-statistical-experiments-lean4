import Tables

noncomputable section
namespace AirySlope
open Set Filter Topology

structure Solution (A B : ℝ → ℝ) : Prop where
  first : ∀ x, HasDerivAt A (B x) x
  second : ∀ x, HasDerivAt B (x*A x) x
  positive : ∀ x, 0 ≤ x → 0 < A x
  decay : Tendsto B atTop (𝓝 0)

def g (A B : ℝ → ℝ) (x : ℝ) := -B x / A x

def P (A B : ℝ → ℝ) (x : ℝ) := B x ^ 2 - x*A x ^ 2

def H (A B : ℝ → ℝ) (x : ℝ) := A x ^ 2 - 2*g A B x * P A B x

def dg (A B : ℝ → ℝ) (x : ℝ) := g A B x ^ 2 - x

def ddg (A B : ℝ → ℝ) (x : ℝ) := 2*g A B x * dg A B x - 1

variable {A B : ℝ → ℝ} {x : ℝ}

theorem dg_eq (B : ℝ → ℝ) (a : A x ≠ 0) : dg A B x = P A B x / A x ^ 2 := by
  unfold dg g P
  field_simp

theorem ddg_eq (B : ℝ → ℝ) (a : A x ≠ 0) : ddg A B x = -H A B x / A x ^ 2 := by
  rw [ddg,dg_eq B a,H]
  field_simp
  ring

theorem P_deriv (s : Solution A B) (x : ℝ) : HasDerivAt (P A B) (-(A x ^ 2)) x := by
  convert! ((s.second x).pow 2).sub ((hasDerivAt_id' x).mul ((s.first x).pow 2)) using 1
  norm_num
  ring

theorem g_deriv (s : Solution A B) (a : A x ≠ 0) : HasDerivAt (g A B) (dg A B x) x := by
  rw [dg_eq B a]
  convert! (s.second x).neg.div (s.first x) a using 1
  rw [P,Pi.neg_apply]
  ring

theorem dg_deriv (s : Solution A B) (a : A x ≠ 0) :
    HasDerivAt (dg A B) (ddg A B x) x := by
  convert! ((g_deriv s a).pow 2).sub (hasDerivAt_id' x) using 1
  norm_num [ddg]

theorem H_deriv (s : Solution A B) (a : A x ≠ 0) :
    HasDerivAt (H A B) (-2 * dg A B x * P A B x) x := by
  convert! ((s.first x).pow 2).sub (((g_deriv s a).const_mul 2).mul (P_deriv s x)) using 1
  norm_num
  unfold g
  field_simp
  ring

theorem first_log (s : Solution A B) (a : A x ≠ 0) :
    HasDerivAt (fun y => Real.log (A y)) (-g A B x) x := by
  rw [g,neg_div,neg_neg]
  exact (s.first x).log a

theorem second_log (s : Solution A B) (a : A x ≠ 0) :
    HasDerivAt (deriv (fun y => Real.log (A y))) (-dg A B x) x := by
  apply (g_deriv s a).neg.congr_of_eventuallyEq
  filter_upwards [(s.first x).continuousAt.eventually_ne a] with y hy
  exact (first_log s hy).deriv

theorem third_log (s : Solution A B) (a : A x ≠ 0) :
    HasDerivAt (deriv (deriv (fun y => Real.log (A y)))) (-ddg A B x) x := by
  apply (dg_deriv s a).neg.congr_of_eventuallyEq
  filter_upwards [(s.first x).continuousAt.eventually_ne a] with y hy
  exact (second_log s hy).deriv

end AirySlope
