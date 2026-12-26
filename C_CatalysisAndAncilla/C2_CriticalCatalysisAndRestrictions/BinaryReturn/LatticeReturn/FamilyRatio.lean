import LatticeReturn.Core

noncomputable section
namespace LatticeReturn
open Real

private theorem cosh_split (u : ℝ) :
    cosh (2*u)-1 = (cosh u-1) * (2*(cosh u+1)) := by
  rw [cosh_two_mul,sinh_sq]
  ring

private theorem ratio_step {c : ℝ} (hc : 0 < c) :
    let g := fun t : ℝ => 2*(cosh (c*t)+1)
    (∀ t, 0 < g t) ∧ StrictMonoOn g (Set.Ioi 0) ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivAt g d (1/2:ℝ) := by
  refine ⟨fun t => by dsimp only; positivity,?_,?_⟩
  · intro x hx y hy h
    exact mul_lt_mul_of_pos_left (add_lt_add_left
      (cosh_strictMonoOn (mul_nonneg hc.le (Set.mem_Ioi.mp hx).le)
        (mul_nonneg hc.le (Set.mem_Ioi.mp hy).le) (mul_lt_mul_of_pos_left h hc)) _) (by norm_num)
  · have h := (((hasDerivAt_id' (1/2:ℝ)).const_mul c).cosh.add_const 1).const_mul 2
    exact ⟨_,by positivity,h⟩

theorem cosh_ratio (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℝ → ℝ, (∀ t : ℝ, cosh ((2:ℝ)^n*t)-1 = (cosh t-1) * f t) ∧
      StrictMonoOn f (Set.Ioi 0) ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt f d (1/2:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨_,mono,hd⟩ := ratio_step (show (0:ℝ) < 1 by norm_num)
    refine ⟨_,?_,mono,hd⟩
    intro t
    rw [pow_one,one_mul,cosh_split]
  | succ n hn ih =>
    obtain ⟨f,hf,mono,d,hd,der⟩ := ih
    have hp (x : ℝ) (hx : 0 < x) : 0 < f x := by
      have h : 0 < cosh ((2:ℝ)^n*x)-1 := sub_pos.mpr (one_lt_cosh.mpr (by positivity))
      rw [hf] at h
      exact pos_of_mul_pos_right h (sub_nonneg.mpr (one_le_cosh _))
    let g (t : ℝ) := 2*(cosh ((2:ℝ)^n*t)+1)
    obtain ⟨pos,inc,e,he,de⟩ := ratio_step (show (0:ℝ) < 2^n by positivity)
    refine ⟨fun t => f t * g t,?_,?_,_,?_,der.mul de⟩
    · intro t
      rw [pow_succ',mul_assoc,cosh_split,hf,mul_assoc]
    · intro x hx y hy h
      exact mul_lt_mul (mono hx hy h) (inc hx hy h).le (pos x) (hp y hy).le
    exact add_pos (mul_pos hd (pos _)) (mul_pos (hp _ (by norm_num)) he)

end LatticeReturn
