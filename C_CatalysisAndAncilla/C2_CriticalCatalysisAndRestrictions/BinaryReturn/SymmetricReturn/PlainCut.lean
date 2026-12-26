import SymmetricReturn.PlainKernel
noncomputable section
namespace SymmetricReturn
open LatticeReturn AuxiliaryRadius QuantumCommon Real Filter Topology
set_option maxHeartbeats 1200000
variable {C D : Step} {J : ℝ}

theorem Plain.upper (h : Contact C D J) (d : ℕ)
    (cmp : Comparison (C.variance 0) (D.variance 0) 0 ((d:ℝ)*J)) :
    ∀ᶠ n : ℕ in atTop, plainBlocks C.diagonal D.diagonal n (n-d) := by
  have u : ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, 0 ≤ j → j ≤ ((n-d:ℕ):ℤ) →
      C.S n 0 j ≤ exp ((d:ℝ)*J) * D.S (n-d) 0 j := by
    by_contra bad
    rw [not_eventually,frequently_atTop] at bad
    push Not at bad
    choose M hb a h₀ h₁ h₂ using bad
    have top : Tendsto M atTop atTop := tendsto_atTop_mono hb tendsto_id
    have hL : Tendsto (fun n => ((0:ℤ):ℝ)/√(M n:ℝ)) atTop (𝓝 0) := by simp
    obtain ⟨i,hi⟩ := zones (j:=a) (L:=fun _ => 0) h C.local_limit C.local_bound D.local_limit
      D.local_bound d (middle h d) cmp top hL h₀ (fun n => by simpa using h₁ n)
    exact (h₂ i).not_ge hi
  filter_upwards [u,eventually_ge_atTop d] with n he hn
  rw [Plain.criterion h (Nat.sub_le _ _),Nat.sub_sub_self hn]
  exact he

theorem Plain.lower (h : Contact C D J) (d : ℕ)
    (gap : exp ((d:ℝ)*J)*(curve (D.variance 0) 0+curve (D.variance 0) 0) <
        curve (C.variance 0) 0+curve (C.variance 0) 0) :
    ∀ᶠ n : ℕ in atTop, ¬plainBlocks C.diagonal D.diagonal n (n-d) := by
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  have hm := tendsto_sub_atTop_nat d
  have zero (M : ℕ → ℕ) : Tendsto (fun n => ((0:ℤ):ℝ)/√(M n:ℝ)) atTop (𝓝 0) := by simp
  have f := (sqrt_shift hn d).mul (C.center_limit (L:=fun _=>0) (j:=fun _=>0)
    C.local_limit C.local_bound hn (zero _) (zero _))
  simp only [one_mul,neg_zero,sub_zero] at f
  have g := (D.center_limit (L:=fun _=>0) (j:=fun _=>0) D.local_limit D.local_bound hm
    (zero _) (zero _)).const_mul (exp ((d:ℝ)*J))
  simp only [neg_zero,sub_zero] at g
  have less := g.eventually_lt f (by
    rw [mul_left_comm (exp _)]
    exact mul_lt_mul_of_pos_left gap kernel_pos)
  filter_upwards [less,(Far.real_top hn).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop d] with n lt pos hd
  rw [← mul_assoc (_ / _),div_mul_cancel₀ _ (sqrt_pos.mpr pos).ne',mul_left_comm (exp _)] at lt
  intro p
  have le := (Plain.criterion h (Nat.sub_le n d)).mp p 0 le_rfl (by omega)
  rw [Nat.sub_sub_self hd] at le
  exact (lt_of_mul_lt_mul_left lt (sqrt_nonneg _)).not_ge le

theorem ordinary_cut (h : Contact C D J) (hj : 0 < J) (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) :
    ∀ᶠ n : ℕ in atTop, plainBlocks C.diagonal D.diagonal n (n-k) ∧
      ¬plainBlocks C.diagonal D.diagonal n (n-(k-1)) := by
  have hv := D.variance_pos 0
  have hu := C.variance_pos 0
  rw [log_sqrt (div_nonneg hv.le hu.le),log_div hv.ne' hu.ne'] at level
  refine (Plain.upper h k ?_).and (Plain.lower h (k-1) ?_)
  · intro x
    simp only [sub_zero,neg_zero,mul_add]
    have lt : curve (C.variance 0) x < exp ((k:ℝ)*J) * curve (D.variance 0) x := by
      rw [curve,curve,← exp_add,exp_lt_exp]
      have l := div_le_div_of_nonneg_left (sq_nonneg x)
        (show 0 < 2*C.variance 0 by positivity)
        (mul_le_mul_of_nonneg_left h.spread.le (show (0:ℝ) ≤ 2 by norm_num))
      linarith
    exact add_lt_add lt lt
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,mul_add]
  have lt : exp (((k:ℝ)-1)*J) * curve (D.variance 0) 0 < curve (C.variance 0) 0 := by
    rw [curve,curve,← exp_add,exp_lt_exp]
    norm_num
    linarith
  exact add_lt_add lt lt

theorem ordinary_max (h : Contact C D J) (hj : 0 < J) (k : ℕ) (hk : 2 ≤ k)
    (level : log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, plainBlocks C.diagonal D.diagonal n m ↔ m ≤ n-k := by
  have stable := plain_stable C.diagonal D.diagonal (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  filter_upwards [ordinary_cut h hj k hk level,eventually_ge_atTop k] with n np hn
  intro m
  refine ⟨fun p => ?_,stable.down np.1⟩
  by_contra! bad
  exact np.2 (stable.down p (by omega))

end SymmetricReturn
