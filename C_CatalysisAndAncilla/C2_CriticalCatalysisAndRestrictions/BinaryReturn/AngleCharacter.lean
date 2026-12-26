import AngleJoint

noncomputable section
namespace AngleExtension
open Real Filter Topology
set_option maxHeartbeats 1500000

structure Character (f : ℝ → ℝ) : Prop where
  unit : f 0 = 1
  pos : ∀ x, 0 ≤ x → 0 ≤ f x
  mul : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x * f y
  bound : ∃ M : ℝ, ∀ x, 0 ≤ x → f x ≤ M

namespace Character
variable {f : ℝ → ℝ} (h : Character f)
include h

theorem nat (x : ℝ) (p : 0 ≤ x) (n : ℕ) : f (n*x) = f x ^ n := by
  induction n with
  | zero => simp [h.unit]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,h.mul _ _ (by positivity) p,ih,pow_succ]

theorem small {x : ℝ} (p : 0 ≤ x) : f x ≤ 1 := by
  by_contra! q
  obtain ⟨M,m⟩ := h.bound
  obtain ⟨n,t⟩ := pow_unbounded_of_one_lt M q
  rw [← h.nat x p] at t
  exact t.not_ge (m _ (by positivity))

theorem decreasing {x y : ℝ} (p : 0 ≤ x) (e : x ≤ y) : f y ≤ f x := by
  have k := sub_nonneg.mpr e
  calc
    _ = f x * f (y-x) := by rw [← h.mul x _ p k,add_sub_cancel]
    _ ≤ _ := mul_le_of_le_one_right (h.pos _ p) (h.small k)

theorem singular {x : ℝ} (p : 0 ≤ x) (z : f x = 0) (y : ℝ) (q : 0 < y) : f y = 0 := by
  obtain ⟨n,k⟩ := exists_nat_gt (x/y)
  have w : x < n * y := (div_lt_iff₀ q).mp k
  have t := h.decreasing p w.le
  rw [h.nat y q.le,z] at t
  exact le_antisymm (le_of_not_gt fun a => (pow_pos a n).not_ge t) (h.pos _ q.le)

theorem regular (g : ∀ x, 0 ≤ x → 0 < f x) (x : ℝ) (p : 0 ≤ x) :
    log (f x) = x * log (f 1) := by
  have integer (n : ℕ) : log (f n) = n * log (f 1) := by
    simpa using congrArg log (h.nat 1 zero_le_one n) |>.trans (Real.log_pow _ _)
  have e (n : ℕ) :
      (n:ℝ) * |log (f x) - x*log (f 1)| ≤ -log (f 1) := by
    let m := ⌊(n:ℝ)*x⌋₊
    have m₀ : (m:ℝ) ≤ n*x := Nat.floor_le (by positivity)
    have m₁ : (n:ℝ)*x < m+1 := Nat.lt_floor_add_one _
    have l := log_le_log (g ((m+1:ℕ):ℝ) (by positivity))
      (h.decreasing (x := n*x) (by positivity) (by push_cast; exact m₁.le))
    have r := log_le_log (g (n*x) (by positivity)) (h.decreasing (by positivity) m₀)
    rw [integer,h.nat x p n,Real.log_pow,Nat.cast_succ] at l
    rw [integer,h.nat x p n,Real.log_pow] at r
    have a := Real.log_nonpos (h.pos _ zero_le_one) (h.small zero_le_one)
    rw [← abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),← abs_mul,abs_le]
    constructor
    · linarith only [l,mul_le_mul_of_nonpos_right m₀ a]
    linarith only [r,mul_le_mul_of_nonpos_right m₁.le a]
  by_contra z
  have c := abs_pos.mpr (sub_ne_zero.mpr z)
  obtain ⟨n,k⟩ := exists_nat_gt (-log (f 1) / |log (f x) - x * log (f 1)|)
  exact ((div_lt_iff₀ c).mp k).not_ge (e n)

theorem classify : (∀ x, 0 < x → f x = 0) ∨
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x, 0 ≤ x → f x = exp (-x*b) := by
  by_cases g : ∀ x, 0 ≤ x → 0 < f x
  · refine Or.inr ⟨-log (f 1),neg_nonneg.mpr
      (log_nonpos (h.pos _ zero_le_one) (h.small zero_le_one)),?_⟩
    intro x p
    rw [neg_mul_neg,← h.regular g x p,exp_log (g x p)]
  push Not at g
  obtain ⟨x,p,z⟩ := g
  exact Or.inl (h.singular p (z.antisymm (h.pos _ p)))

end Character
end AngleExtension
