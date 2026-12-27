import Mathlib

namespace ChebyshevSelector
open Polynomial Finset Real
variable {m K L s n : ℕ}

scoped notation "BinPoly" => (fun k : ℕ =>
  Polynomial.C ((Nat.factorial k : ℝ)⁻¹) * descPochhammer ℝ k)
scoped notation "SelectB" => (fun m k : ℕ =>
  Polynomial.C ((Nat.choose m k : ℝ)⁻¹) * BinPoly k)
scoped notation "SelectP" => (fun m k : ℕ => 1 - SelectB m k)
scoped notation "ScaleLog" => (fun m k : ℕ => Real.log (Real.exp 1 * (m:ℝ) / k))

theorem bin_nat (t k : ℕ) : (BinPoly k).eval (t:ℝ) = (t.choose k : ℝ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div,eval_mul,eval_C,div_eq_inv_mul]

theorem bin_zero : BinPoly 0 = 1 := by simp

theorem bin_degree (k : ℕ) : (BinPoly k).natDegree ≤ k := by
  exact natDegree_mul_le.trans (by simp [descPochhammer_natDegree])

theorem bin_step (s : ℕ) :
    BinPoly (s+1) * C ((s:ℝ)+1) = BinPoly s * (X - C (s:ℝ)) := by
  have hn : (s:ℝ)+1 ≠ 0 := by positivity
  have h : ((↑(s+1).factorial : ℝ)⁻¹) * ((s:ℝ)+1) = (↑s.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv_rev,mul_assoc,
      inv_mul_cancel₀ hn,mul_one]
  dsimp only
  rw [descPochhammer_succ_right,← h,map_mul,map_natCast]
  ring

theorem bin_one_le (s : ℕ) {x : ℝ} (hx : s ≤ x) : 1 ≤ (BinPoly s).eval x := by
  have he : (BinPoly s).eval (s:ℝ) = 1 := by rw [bin_nat,Nat.choose_self,Nat.cast_one]
  rw [← he,eval_mul,eval_mul,eval_C,eval_C]
  exact mul_le_mul_of_nonneg_left (monotoneOn_descPochhammer_eval s
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hx) (by positivity)

theorem bin_nonneg (s : ℕ) {x : ℝ} (hx : s ≤ x) : 0 ≤ (BinPoly s).eval x :=
  zero_le_one.trans (bin_one_le s hx)

theorem select_degree (m K : ℕ) :
    (SelectB m K).natDegree ≤ K ∧ (SelectP m K).natDegree ≤ K := by
  have h : (SelectB m K).natDegree ≤ K :=
    natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using bin_degree K)
  exact ⟨h,(natDegree_sub_le _ _).trans (max_le (by simp) h)⟩

theorem select_bound (hm : 2*K ≤ m) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ m) :
    |(SelectB m K).eval t| ≤ 1 ∧
    0 ≤ (SelectP m K).eval t ∧ (SelectP m K).eval t ≤ 2 := by
  have h : |(BinPoly K).eval t| ≤ (m.choose K : ℝ) := by
    rw [← bin_nat,eval_mul,eval_mul,eval_C,eval_C,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (↑K.factorial:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [descPochhammer_eval_eq_prod_range,descPochhammer_eval_eq_prod_range,Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
    have hj' := mem_range.mp hj
    have hm' : 2*(j:ℝ) ≤ m := by exact_mod_cast (by omega : 2*j ≤ m)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hx : 0 < (m.choose K:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : K ≤ m)
  have hy : |(SelectB m K).eval t| ≤ 1 := by
    rw [eval_mul,eval_C,abs_mul,abs_of_pos (inv_pos.mpr hx),← div_eq_inv_mul]
    exact (div_le_one hx).mpr h
  refine ⟨hy,?_⟩
  rw [eval_sub,eval_one]
  exact ⟨sub_nonneg.mpr (abs_le.mp hy).2,by linarith [(abs_le.mp hy).1]⟩

theorem select_low {t : ℕ} (h : t < K) :
    (SelectP m K).eval (t:ℝ) = 1 := by
  rw [eval_sub,eval_mul,bin_nat,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,sub_zero,
    eval_one]

theorem scale_log (hK : 0 < K) (hm : K ≤ m) : 1 ≤ ScaleLog m K := by
  apply (le_log_iff_exp_le (by have : 0 < m := hK.trans_le hm; positivity)).mpr
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (exp_pos 1).le

theorem choose_cap (hK : 0 < K) (hm : K ≤ m) :
    (m.choose K : ℝ) ≤ Real.exp (K * ScaleLog m K) := by
  have hm' := hK.trans_le hm
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  refine le_trans ((single_le_sum (f := fun i => (m.choose i:ℝ))
    (s := range (K+1)) (fun _ _ => by positivity) (by simp : K ∈ range (K+1))).trans
    (Real.sum_choose_le_exp_pow hm)) ?_
  rw [div_mul_eq_mul_div]

end ChebyshevSelector
