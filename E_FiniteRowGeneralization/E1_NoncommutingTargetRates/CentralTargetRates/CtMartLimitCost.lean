import CtMartLimitSlope

namespace CentralTargetRates
open Real Filter Topology

theorem scaling_room {r c p g : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hp : 0 < p) (hg : 0 < g) :
    ∃ B : ℝ, 0 < B ∧ ∀ n k : ℕ, (k:ℝ) ≤ r*n →
      exp (-B*n) / (p^k * g^k) ≤ exp (-(c*n/2)) := by
  let a := (p*g)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨c + r*a,by positivity,fun n k h => ?_⟩
  rw [← mul_pow,div_eq_mul_inv,← inv_pow]
  refine (mul_le_mul_of_nonneg_left (exp_rate_pow ha.le k) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h ha.le,
    mul_nonneg hc.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem scaling_cost {r t B C : ℝ} (d : ℕ) (hr : 0 < r) (ht : 0 < t)
    (hB : 0 < B) (hC : 1 ≤ C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧ ∀ n m l : ℕ, 1 ≤ n →
      (m:ℝ) ≤ r*n → t*n/2 ≤ (l:ℝ) →
      ∃ δ : ℝ, 0 < δ ∧ C^n * √(2^m * ε^l) ≤ δ ∧
        (d:ℝ)^m * (2*δ) ≤ exp (-B*n) ∧ 2^m * ε^l ≤ exp (-B*n) := by
  let L := B + d*r + 1
  let U := 4 * (C + r + L) / t
  have hC' : 0 < C := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  have hUt : U*t = 4*(C+r+L) := div_mul_cancel₀ _ ht.ne'
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (-U))] with ε hε
  obtain ⟨hε,hε'⟩ := hε
  refine ⟨hε,hε'.le.trans (exp_le_one_iff.mpr (by linarith)),?_⟩
  intro n m l hn hm hl
  let δ := exp (-L*n)
  have hδ : 0 < δ := exp_pos _
  have hcost : C^n * √(2^m * ε^l) ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    rw [mul_pow,sq_sqrt (by positivity)]
    have h1 : ε^l ≤ exp (l*(-U)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ hε.le hε'.le _
    calc
      _ ≤ exp (n*C)^2 * (exp (m*2) * exp (l*(-U))) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (exp_rate_pow hC'.le n) 2)
          (mul_le_mul (exp_rate_pow (by norm_num : (0:ℝ) ≤ 2) m) h1
            (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ δ^2 := by
        unfold δ
        rw [sq,sq,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
        linarith only [hm,mul_le_mul_of_nonneg_right hl hU.le,
          congrArg (· * (n:ℝ)) hUt]
  refine ⟨δ,hδ,hcost,?_,?_⟩
  · have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h₂ : 2 ≤ exp (n:ℝ) := by linarith [add_one_le_exp (n:ℝ)]
    calc
      _ ≤ exp (m*(d:ℝ)) * (exp (n:ℝ) * δ) := mul_le_mul
        (exp_rate_pow (Nat.cast_nonneg _) _) (mul_le_mul_of_nonneg_right h₂ hδ.le)
        (by positivity) (by positivity)
      _ ≤ _ := by
        unfold δ L
        rw [← exp_add,← exp_add,exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg d)]
  · have hs : √(2^m * ε^l) ≤ δ :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hC)).trans hcost
    refine (sqrt_le_iff.mp hs).2.trans ?_
    unfold δ
    rw [sq,← exp_add,exp_le_exp]
    have hu : B ≤ L := by unfold L; linarith [mul_nonneg (Nat.cast_nonneg d) hr.le]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),
      mul_nonneg hL.le (Nat.cast_nonneg n)]

end CentralTargetRates
