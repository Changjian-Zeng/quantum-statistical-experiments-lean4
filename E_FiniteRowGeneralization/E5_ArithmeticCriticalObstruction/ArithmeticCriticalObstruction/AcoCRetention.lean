import AcoCWord

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem gamma_bounds : 0 < gamma ∧ gamma ≤ (1:ℝ)/256 := by
  rw [gamma_eq]
  exact ⟨by positivity,(pow_le_pow_of_le_one (by positivity)
    (by norm_num : (2:ℝ)⁻¹ ≤ 1) (by decide : 8 ≤ 384)).trans (by norm_num)⟩

theorem retention_nonneg (x : Word n) (s : Finset (Fin n)) : 0 ≤ retention x s := by
  have hg := gamma_bounds
  exact mul_nonneg (pow_nonneg hg.1.le _) (pow_nonneg (by linarith) _)

theorem retention_sum (x : Word n) :
    (∑ s ∈ (spots x).powerset, retention x s) = 1 := by
  have h := sum_powerset_apply_card (x := spots x)
    (fun i => gamma^i * (1-gamma)^((spots x).card-i))
  refine h.trans ?_
  have he : (gamma + (1-gamma))^(spots x).card = 1 := by rw [add_sub_cancel,one_pow]
  refine Eq.trans ?_ he
  rw [add_pow]
  exact sum_congr rfl (fun i _ => by rw [nsmul_eq_mul,mul_comm])

theorem retention_cap (x : Word n) (l : ℕ) :
    (∑ s ∈ (spots x).powerset, if l ≤ s.card then retention x s else 0) ≤
      (2:ℝ)^n * gamma^l := by
  have hg := gamma_bounds
  calc
    _ ≤ ∑ _s ∈ (spots x).powerset, gamma^l := by
      apply sum_le_sum
      intro s _
      split
      · unfold retention
        refine (mul_le_of_le_one_right (pow_nonneg hg.1.le _) ?_).trans
          (pow_le_pow_of_le_one hg.1.le (by linarith) ‹_›)
        exact pow_le_one₀ (by linarith) (by linarith)
      exact pow_nonneg hg.1.le _
    _ ≤ _ := by
      rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (spots_le x))
        (pow_nonneg hg.1.le _)

theorem retention_complement (x : Word n) (l : ℕ) (hl : 0 < l) :
    (∑ s ∈ (spots x).powerset, if l ≤ s.card then retention x s else 0) ≤
      1 - (1-gamma)^n := by
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (retention_sum x).le
  have hg := gamma_bounds
  have h0 : (1-gamma)^n ≤ retention x ∅ := by
    simp only [retention,card_empty,pow_zero,one_mul,Nat.sub_zero]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (spots_le x)
  have he : ∅ ∈ (spots x).powerset := mem_powerset.mpr (empty_subset _)
  apply le_trans (add_le_add_right h0 _)
  rw [← sum_erase_add (spots x).powerset _ he,← sum_erase_add (spots x).powerset (retention x) he]
  simp only [card_empty,not_le.mpr hl,ite_false,add_zero]
  apply add_le_add_left
  exact sum_le_sum fun a _ => by split; exact le_rfl; exact retention_nonneg x a

end ArithmeticCriticalObstruction
