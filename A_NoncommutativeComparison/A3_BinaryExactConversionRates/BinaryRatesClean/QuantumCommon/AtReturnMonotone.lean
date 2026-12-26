import QuantumCommon.AtReturnCompare

noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1600000

variable {a b c u v : ℝ}

theorem atReturn_half {p : ℝ} (ha : 0 < a) (hp : 0 < p) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    min 1 (√(p/a)) ≤ exp (u/2*(log p-log a)) := by
  have h : 0 < p/a := div_pos hp ha
  have he := atReturn_min one_pos (sqrt_pos.mpr h) hu
  rw [one_rpow,one_mul,rpow_def_of_pos (sqrt_pos.mpr h),log_sqrt h.le,
    log_div hp.ne' ha.ne'] at he
  exact he.trans_eq (congrArg exp (by ring))

theorem atReturn_ratio {p q d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    d * min 1 (√(p/a)) * min 1 (√(q/b)) ≤
      exp ((atScore a b c u v-atScore p q d u v)/2)*c := by
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (atReturn_half ha hp hu) hd.le)
    (atReturn_half hb hq hv) (by positivity) (by positivity)).trans_eq ?_
  have ee : (atScore a b c u v-atScore p q d u v)/2 + log c =
      log d + u/2*(log p-log a) + v/2*(log q-log b) := by unfold atScore; ring
  have hh := congrArg exp ee
  rw [exp_add,exp_log hc,exp_add,exp_add,exp_log hd] at hh
  exact hh.symm

/-- Passing to a single tag loses at most twice the logarithm of the number
    of target tags, also at the four corners of the square. -/
theorem atReturn_mono_score {J : Type} [Fintype J] [Nonempty J] {p q d : J → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hd : ∀ j, 0 < d j)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : c ≤ ∑ j, d j * min 1 (√(p j/a)) * min 1 (√(q j/b))) :
    ∃ j, atScore (p j) (q j) (d j) u v ≤ atScore a b c u v + 2*log (Fintype.card J) := by
  let S := fun j => atScore (p j) (q j) (d j) u v
  let X := atScore a b c u v
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ S Finset.univ_nonempty
  have he (i) : d i * min 1 (√(p i/a)) * min 1 (√(q i/b)) ≤ exp ((X-S j)/2)*c := by
    refine (atReturn_ratio ha hb hc (hp i) (hq i) (hd i) hu hv).trans ?_
    apply mul_le_mul_of_nonneg_right _ hc.le
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hj i (Finset.mem_univ _)) X) (by norm_num)
  have ht := h.trans (Finset.sum_le_sum (fun i _ => he i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at ht
  have hu' : 1 ≤ (Fintype.card J:ℝ) * exp ((X-S j)/2) :=
    le_of_mul_le_mul_right (by simpa using ht) hc
  have hl := log_le_log one_pos hu'
  rw [log_one,log_mul (by positivity) (by positivity),log_exp] at hl
  refine ⟨j,?_⟩
  change S j ≤ X + _
  linarith

end QuantumCommon
