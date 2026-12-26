import QuantumCommon.WinPolyGrid

/-! A single rational mesh for a whole interval of widths.
The number of points is quadratic at fixed slack and cubic when
the logarithmic slack is the reciprocal of the block length. -/

noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1300000

variable {L A B ε r : ℝ}

/-- One size suffices for every width and every slack in the displayed
ranges. The integer factor k controls the reciprocal logarithmic slack. -/
theorem winPolyCard_uniform (hl : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ M : ℕ, ∀ n k : ℕ, 0 < k → ∃ N : ℕ,
      (winNetNat N).card ≤ M*(n+1)^2*k ∧
      ∀ r : ℝ, log r ≤ B → ε ≤ (k:ℝ)*log r →
        ∀ W : ℝ, 0 ≤ W → W ≤ L*n + A → WinSize W r N := by
  let D := 2*(L+A)+B
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (max D (D^2 * exp 1 / ε)))
  obtain ⟨h₂,hmax⟩ := max_lt_iff.mp hm
  obtain ⟨hD,hE⟩ := max_lt_iff.mp hmax
  have hm₂ : 2 ≤ m := by exact_mod_cast h₂.le
  refine ⟨2*m,fun n k hk => ⟨m*(n+1)^2*k,?_,?_⟩⟩
  · apply (winNetNat_card _).trans
    rw [Nat.mul_assoc 2 m, Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  intro r hr hr' W hw hw'
  have hp := pos_of_mul_pos_right (he.trans_le hr') (Nat.cast_nonneg _)
  have hn : 1 ≤ (n:ℝ)+1 := by simp
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hN : 2 ≤ m*(n+1)^2*k :=
    hm₂.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (n+1)^2)).trans
      (Nat.le_mul_of_pos_right _ hk))
  have hW : 2*W+log r ≤ D*((n:ℝ)+1) := by
    unfold D
    linarith only [hw',hr,hl,mul_nonneg ha (Nat.cast_nonneg n),
      mul_nonneg hb (Nat.cast_nonneg n)]
  refine ⟨hw,hN,?_,?_⟩
  · push_cast
    apply hW.trans
    exact (mul_le_mul hD.le (le_self_pow₀ hn (by norm_num : (2:ℕ) ≠ 0))
      (by positivity) (Nat.cast_nonneg _)).trans (le_mul_of_one_le_right (by positivity) hk')
  · push_cast
    calc
      _ ≤ (D*((n:ℝ)+1))^2 * exp 1 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hW 2) (exp_pos _).le
      _ = (D^2 * exp 1) * ((n:ℝ)+1)^2 := by ring
      _ ≤ ((m:ℝ) * ((k:ℝ)*log r)) * ((n:ℝ)+1)^2 :=
        mul_le_mul_of_nonneg_right (((div_lt_iff₀ he).mp hE).le.trans
          (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _))) (sq_nonneg _)
      _ = _ := by ring

theorem winPolyCard_affine (hl : 0 ≤ L) (ha : 0 ≤ A) (hr : 1 < r) :
    ∃ M : ℕ, ∀ n : ℕ, ∃ N : ℕ, (winNetNat N).card ≤ M*(n+1)^2 ∧
      ∀ W : ℝ, 0 ≤ W → W ≤ L*n + A → WinSize W r N := by
  have hh := log_pos hr
  obtain ⟨M,hM⟩ := winPolyCard_uniform hl ha hh.le hh
  refine ⟨M,fun n => ?_⟩
  obtain ⟨N,hN,h⟩ := hM n 1 one_pos
  exact ⟨N,by simpa only [mul_one] using hN,h r le_rfl (by simp)⟩

theorem winPolyCard (hl : 0 ≤ L) (hr : 1 < r) :
    ∃ M : ℕ, ∀ n : ℕ, ∃ N : ℕ,
      WinSize (L*n) r N ∧ (winNetNat N).card ≤ M*(n+1)^2 := by
  obtain ⟨M,hM⟩ := winPolyCard_affine hl (le_refl 0) hr
  refine ⟨M,fun n => ?_⟩
  obtain ⟨N,hN,h⟩ := hM n
  exact ⟨N,h _ (by positivity) (by simp),hN⟩

theorem winPolyCard_cubic (hl : 0 ≤ L) (ha : 0 ≤ A) :
    ∃ M : ℕ, ∀ n : ℕ, 0 < n → ∃ N : ℕ, (winNetNat N).card ≤ M*(n+1)^3 ∧
      ∀ r : ℝ, log r = (n:ℝ)⁻¹ → ∀ W : ℝ, 0 ≤ W → W ≤ L*n + A → WinSize W r N := by
  obtain ⟨M,hM⟩ := winPolyCard_uniform hl ha (zero_le_one : (0:ℝ) ≤ 1) one_pos
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨N,hN,h⟩ := hM n n hn
  refine ⟨N,hN.trans ?_,fun r hr => h r ?_ ?_⟩
  · rw [pow_succ (n+1) 2, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ n)
  · rw [hr]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  · rw [hr,mul_inv_cancel₀ (by positivity)]

end QuantumCommon
