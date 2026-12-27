import AcoCRetention

namespace ArithmeticCriticalObstruction
open Finset

variable {n p q l : ℕ}

theorem free_mass (n : ℕ) :
    (∑ x : Word n, (1/256:ℝ)^free x) = (259/256:ℝ)^n := by
  let f (a : Flag) : ℝ := if a = special then 1 else 1/256
  have hf : ∑ a : Flag, f a = 259/256 := by
    rw [Fintype.sum_prod_type]
    norm_num [f,Fintype.sum_bool,special]
  have hx (x : Word n) : (1/256:ℝ)^free x = ∏ i, f (x i) := by
    have h : (univ.filter (fun i => ¬ x i = special)).card = free x := by
      have he := card_filter_add_card_filter_not (s := univ) (fun i => x i = special)
      simp only [card_univ,Fintype.card_fin] at he
      unfold free spots
      omega
    simp only [f,prod_ite,prod_const_one,one_mul,prod_const,h]
  rw [← hf]
  simp_rw [hx]
  rw [← Fintype.prod_sum (fun _ : Fin n => f),prod_const,card_univ,Fintype.card_fin]

theorem free_count (S : Finset (Word n)) (l : ℕ) :
    ((S.filter (fun x => free x < l)).card:ℝ) ≤ (256:ℝ)^l * (259/256:ℝ)^n := by
  let R := S.filter (fun x => free x < l)
  rw [← free_mass, mul_sum]
  calc
    (R.card:ℝ) = ∑ _x ∈ R, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ R, (256:ℝ)^l * (1/256:ℝ)^free x := by
      refine sum_le_sum fun x hx => ?_
      have hl := (mem_filter.mp hx).2.le
      calc
        (1:ℝ) = 256^free x * (1/256:ℝ)^free x := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

theorem small_scale {k : ℕ} (hl : 128*l ≤ n) (hk : n ≤ 8*k) :
    (256:ℝ)^l * (259/256:ℝ)^n ≤ 2^k * (1-gamma)^n := by
  have hg := gamma_bounds
  have hb : (259/256:ℝ)^128 ≤ 2^8 * (1-gamma)^128 := by
    have h : (255/256:ℝ) ≤ 1-gamma := by linarith
    exact le_trans (b := 2^8 * (255/256:ℝ)^128) (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h _) (by norm_num))
  refine le_of_pow_le_pow_left₀ (by decide : (128:ℕ) ≠ 0) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) ?_
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm n 128,pow_mul (259/256:ℝ),pow_mul (1-gamma)]
  have he : (256:ℝ)^(l*128) * (2^8)^n ≤ 2^(k*128) := by
    rw [show (256:ℝ) = 2^8 by norm_num,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n)
    (by positivity)) ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg (pow_nonneg (by linarith) _) _)

end ArithmeticCriticalObstruction
