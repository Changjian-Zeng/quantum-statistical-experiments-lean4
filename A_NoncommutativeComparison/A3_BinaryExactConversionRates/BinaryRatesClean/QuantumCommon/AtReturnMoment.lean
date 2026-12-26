import QuantumCommon.AtReturnCompare

noncomputable section
namespace QuantumCommon
open Real

def atSingCost (w r s : ℝ) : ℝ := -2*log (w*r^s)

theorem atSingCost_exp {w r s : ℝ} (hw : 0 < w) (hr : 0 < r) :
    w*r^s = exp (-atSingCost w r s/2) := by
  rw [atSingCost,show -(-2*log (w*r^s))/2 = log (w*r^s) by ring,exp_log (by positivity)]

theorem atSingCost_log {w r s : ℝ} (hw : 0 < w) (hr : 0 < r) (hs : 0 < s) :
    atSingCost w r s = -2*s*log (w^(1/s)*r) := by
  rw [atSingCost,log_mul hw.ne' (by positivity),log_mul (by positivity) hr.ne',
    log_rpow hr,log_rpow hw]
  field_simp

variable {J : Type} [Fintype J] [Nonempty J] {s M : ℝ} {n : ℕ} {w r : J → ℝ}

theorem atReturn_moment_scaled (hs : 0 < s) (hm : 0 < M)
    (hw : ∀ j, 0 < w j) (hr : ∀ j, 0 < r j)
    (h : M^n = ∑ j, (w j)^(1/s)*r j) :
    (∀ j, n*(-2*s*log M) ≤ atSingCost (w j) (r j) s) ∧
      ∃ j, atSingCost (w j) (r j) s ≤ n*(-2*s*log M) + 2*s*log (Fintype.card J) := by
  let f (j : J) := (w j)^(1/s) * r j
  have hp (j) : 0 < f j := mul_pos (rpow_pos_of_pos (hw j) _) (hr j)
  change M^n = ∑ j, f j at h
  constructor
  · intro j
    have hle : f j ≤ M^n := by
      rw [h]
      exact Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ j)
    have hl := log_le_log (hp j) hle
    rw [log_pow] at hl
    rw [atSingCost_log (hw j) (hr j) hs]
    change _ ≤ -2*s*log (f j)
    linarith [mul_le_mul_of_nonneg_left hl hs.le]
  · obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hle : M^n ≤ (Fintype.card J:ℝ)*f j := by
      rw [h]
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum hj
    have hl := log_le_log (pow_pos hm n) hle
    rw [log_pow,log_mul (by positivity) (hp j).ne'] at hl
    refine ⟨j,?_⟩
    rw [atSingCost_log (hw j) (hr j) hs]
    change -2*s*log (f j) ≤ _
    linarith [mul_le_mul_of_nonneg_left hl hs.le]

theorem atReturn_moment (hs : 0 < s) (hu : s ≤ 1) (hm : 0 < M)
    (hw : ∀ j, 0 < w j) (hr : ∀ j, 0 < r j)
    (h : M^n = ∑ j, (w j)^(1/s)*r j) :
    (∀ j, n*(-2*s*log M) ≤ atSingCost (w j) (r j) s) ∧
      ∃ j, atSingCost (w j) (r j) s ≤ n*(-2*s*log M) + 2*log (Fintype.card J) := by
  obtain ⟨h₁,j,h₂⟩ := atReturn_moment_scaled hs hm hw hr h
  have hc : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  exact ⟨h₁,j,h₂.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by linarith : 2*s ≤ 2) (log_nonneg hc)) _)⟩

end QuantumCommon
