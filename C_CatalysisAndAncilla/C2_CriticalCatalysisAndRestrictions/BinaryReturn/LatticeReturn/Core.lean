import Mathlib

noncomputable section
namespace LatticeReturn
open Real Filter Topology

structure Step where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  p : I → ℝ
  l : I → ℤ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  zero : ∃ i, l i = 0
  one : ∃ i, l i = 1
  symm : I ≃ I
  symm_l : ∀ i, l (symm i) = -l i
  symm_p : ∀ i, p (symm i) = p i
attribute [instance] Step.fin Step.dec

namespace Step
variable (E : Step)
def Z (t : ℝ) := ∑ i, E.p i * exp (t * (E.l i : ℝ))
def G (t : ℝ) := log (E.Z t)
def prob (t : ℝ) (i : E.I) := E.p i * exp (t * (E.l i : ℝ)) / E.Z t
def mu (t : ℝ) := ∑ i, E.prob t i * (E.l i : ℝ)
def variance (t : ℝ) := ∑ i, E.prob t i * ((E.l i : ℝ) - E.mu t)^2
def value {n : ℕ} (w : Fin n → E.I) : ℤ := ∑ j, E.l (w j)
def mass (t : ℝ) (n : ℕ) (a : ℤ) :=
  ∑ w : Fin n → E.I, if E.value w = a then ∏ j, E.prob t (w j) else 0
def W (n : ℕ) (a : ℤ) :=
  ∑ w : Fin n → E.I, (∏ j, E.p (w j)) * exp (-|((E.value w : ℝ) - a)| / 2)
def S (n : ℕ) (L j : ℤ) := E.W n (j-L) + E.W n (j+L)
def LocalLimit : Prop :=
  ∀ (N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ) (s x : ℝ), Tendsto N atTop atTop →
    Tendsto t atTop (𝓝 s) →
    Tendsto (fun n => ((a n : ℝ) - (N n : ℝ) * E.mu (t n)) / √(N n : ℝ)) atTop (𝓝 x) →
    Tendsto (fun n => √(N n : ℝ) * E.mass (t n) (N n) (a n)) atTop
      (𝓝 (exp (-(x^2) / (2 * E.variance s)) / √(2 * π * E.variance s)))
def LocalBound : Prop :=
  ∀ (N : ℕ → ℕ) (t : ℕ → ℝ) (s : ℝ), Tendsto N atTop atTop →
    Tendsto t atTop (𝓝 s) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a : ℤ, √(N n : ℝ) * E.mass (t n) (N n) a ≤ C

theorem Z_pos (t : ℝ) : 0 < E.Z t := by
  obtain ⟨i,_⟩ := E.zero
  exact Finset.sum_pos (fun j _ => mul_pos (E.pos j) (exp_pos _)) ⟨i,Finset.mem_univ _⟩
theorem prob_pos (t : ℝ) (i : E.I) : 0 < E.prob t i :=
  div_pos (mul_pos (E.pos i) (exp_pos _)) (E.Z_pos _)
theorem prob_sum (t : ℝ) : ∑ i, E.prob t i = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (E.Z_pos _).ne'
@[simp] theorem Z_zero : E.Z 0 = 1 := by simp [Z,E.total]
@[simp] theorem G_zero : E.G 0 = 0 := by simp [G]
@[simp] theorem prob_zero (i : E.I) : E.prob 0 i = E.p i := by simp [prob]
end Step

structure Contact (C D : Step) (J : ℝ) : Prop where
  left : C.G (1/2) = J
  right : D.G (1/2) = J
  target : ∀ i, D.l i ≤ 1
  large : ∃ i, 1 < C.l i
  below : ∀ t : ℝ, 0 < t → t < 1/2 → C.G t < D.G t
  above : ∀ t : ℝ, 1/2 < t → D.G t < C.G t
  slope : D.mu (1/2) < C.mu (1/2)
  spread : C.variance 0 < D.variance 0

end LatticeReturn
