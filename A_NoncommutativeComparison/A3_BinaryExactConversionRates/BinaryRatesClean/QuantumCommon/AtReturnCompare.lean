import QuantumCommon.AtRead

noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 2000000

theorem atReturn_score {R a b c : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (u v : ℝ) :
    a^(u/2) * b^(v/2) * c * R^((u+v)/2) =
      exp (-atScore (R*a) (R*b) c u v / 2) := by
  have hp : 0 < a^(u/2) * b^(v/2) * c * R^((u+v)/2) := by positivity
  apply log_injOn_pos (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_exp]
  unfold atScore
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hc.ne',
    log_mul (by positivity) (by positivity),log_rpow ha,log_rpow hb,log_rpow hR,
    log_mul hR.ne' ha.ne',log_mul hR.ne' hb.ne']
  ring

theorem atReturn_min {A B s : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    min A B ≤ A^(1-s) * B^s := by
  have h := lt_min ha hb
  have he := mul_le_mul (rpow_le_rpow h.le (min_le_left A B) (sub_nonneg.mpr hs.2))
    (rpow_le_rpow h.le (min_le_right A B) hs.1) (by positivity) (by positivity)
  rwa [← rpow_add h,sub_add_cancel,rpow_one] at he

theorem atReturn_prod_pow {J : Type} (r : J → ℝ) (hr : ∀ j, 0 < r j)
    (s : ℝ) (T : Finset J) : (∏ i ∈ T, r i)^s = ∏ i ∈ T, (r i)^s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      Real.mul_rpow (hr i).le (Finset.prod_nonneg (fun j _ => (hr j).le)),ih]

variable {J : Type} [Fintype J] [Nonempty J] {n m : ℕ}
    {R w s X : ℝ} {r v S : J → ℝ}

theorem atReturn_compare (hn : 0 < n) (hR : 0 < R) (hw : 0 < w)
    (hr : ∀ j, 0 < r j) (hv : ∀ j, 0 < v j) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : w*R^s = exp (-X/2)) (hf : ∀ j, v j * (r j)^s = exp (-S j/2))
    (hc : (R*w)^m ≤ ∑ f : Fin n → J, (∏ i, v (f i)) * min (R^m) (∏ i, r (f i))) :
    ∃ j, S j ≤ (m:ℝ)/n*X + 2*log (Fintype.card J) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ S Finset.univ_nonempty
  let B := exp (-S j/2)
  let A := (R^m)^(1-s)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := exp_pos _
  have hu (f : Fin n → J) : (∏ i, v (f i)) * min (R^m) (∏ i, r (f i)) ≤ A * B^n := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (atReturn_min (pow_pos hR _) (Finset.prod_pos (fun i _ => hr (f i))) hs)
      (Finset.prod_nonneg (fun i _ => (hv (f i)).le))) ?_
    rw [mul_left_comm,atReturn_prod_pow _ (fun i => hr (f i)),
      ← Finset.prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hh (i : Fin n) : v (f i) * r (f i)^s ≤ B := by
      rw [hf]
      exact exp_le_exp.mpr (by linarith [hj (f i) (Finset.mem_univ _)])
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (hv (f i)).le (rpow_nonneg (hr (f i)).le s))
      (fun i _ => hh i)
  have hh : (R*w)^m ≤ A * ((Fintype.card J:ℝ)^n * B^n) := by
    refine (hc.trans (Finset.sum_le_sum (fun f _ => hu f))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,mul_left_comm]
  have heq : A * exp (-X/2)^m = (R*w)^m := by
    rw [← he,mul_pow,mul_pow,show A = (R^(1-s))^m by
      unfold A
      rw [← rpow_natCast_mul hR.le,← rpow_mul_natCast hR.le,mul_comm (m:ℝ)]]
    rw [← mul_pow,← mul_pow,mul_left_comm,← rpow_add hR,sub_add_cancel,rpow_one,mul_comm,mul_pow]
  rw [← heq] at hh
  have hh' := le_of_mul_le_mul_left hh ha
  have hjp : 0 < (Fintype.card J:ℝ) := by positivity
  have hl := log_le_log (show 0 < exp (-X/2)^m by rw [← he]; positivity) hh'
  unfold B at hl
  rw [log_pow,log_exp,log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp] at hl
  refine ⟨j,?_⟩
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith

end QuantumCommon
