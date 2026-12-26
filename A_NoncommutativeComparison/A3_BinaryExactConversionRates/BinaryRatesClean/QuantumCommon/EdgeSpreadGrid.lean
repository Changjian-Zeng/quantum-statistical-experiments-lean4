import QuantumCommon.Weight

/-! A separated arithmetic progression has at most one point in a
fixed central interval. Averaging translates preserves the sum bound. -/
namespace QuantumCommon
open Finset
variable {ι : Type} [Fintype ι]

theorem spread_grid (w d : ι → ℝ) (f : ℕ → ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hb : ∀ t, f 0 t ≤ 1)
    (he : ∀ n t, f (n+1) t = ∑ i, w i * f n (t+d i))
    {ε R D : ℝ} (hp : 0 < ε) (hR : ∀ t, R ≤ |t| → f 0 t ≤ ε)
    (hd : 0 < D) (hg : 2*R < D) (K n : ℕ) (t : ℝ) :
    (∑ k ∈ range K, f n (t + k*D)) ≤ K*ε + 1 := by
  induction n generalizing t with
  | zero =>
    have far (i j : ℕ) (hij : i < j) (hi : |t + i*D| < R) (hj : |t + j*D| < R) : False := by
      have h : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith only [hg,mul_le_mul_of_nonneg_right h hd.le,(abs_lt.mp hi).1,(abs_lt.mp hj).2]
    by_cases h : ∃ k ∈ range K, |t + k*D| < R
    · obtain ⟨a,ha,ha'⟩ := h
      calc
        _ ≤ ∑ k ∈ range K, (ε + if k = a then (1:ℝ) else 0) := by
          refine sum_le_sum fun k _ => ?_
          by_cases hk : k = a
          · rw [ite_eq_left hk]
            exact (hb _).trans (le_add_of_nonneg_left hp.le)
          rw [ite_eq_right hk,add_zero]
          apply hR
          by_contra! ht
          rcases lt_or_gt_of_ne hk with hl | hl
          · exact far k a hl ht ha'
          · exact far a k hl ha' ht
        _ = _ := by simp [sum_add_distrib,ha]
    · push Not at h
      exact (sum_le_sum (fun k hk => hR _ (h k hk))).trans (by simp)
  | succ n ih =>
    simp_rw [he]
    rw [sum_comm]
    calc
      _ ≤ ∑ i, w i * (K*ε + 1) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum]
        simp_rw [show ∀ k : ℕ, t + k*D + d i = t + d i + k*D from fun k => by ring]
        exact mul_le_mul_of_nonneg_left (ih _) (hw i)
      _ = _ := by rw [← sum_mul,hs,one_mul]

end QuantumCommon
