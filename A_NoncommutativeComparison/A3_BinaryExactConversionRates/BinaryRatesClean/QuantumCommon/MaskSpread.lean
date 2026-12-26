import QuantumCommon.TiltWords

/-! The exact normalized overlap is an average of translates of one
two-sided exponential. The starting function decays on both tails
whenever the order is strictly between zero and one. -/
noncomputable section
namespace QuantumCommon
open QCert Real
variable {ι : Type} [Fintype ι]

def spreadMean (w d : ι → ℝ) (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ x, wordWeight w n x *
    min (exp (-s*(t+wordSum d n x))) (exp ((1-s)*(t+wordSum d n x)))

theorem spread_succ (w d : ι → ℝ) (s : ℝ) (n : ℕ) (t : ℝ) :
    spreadMean w d s (n+1) t = ∑ i, w i * spreadMean w d s n (t+d i) := by
  change (∑ x : ι × IxPow ι n, (w x.1 * wordWeight w n x.2) *
      min (exp (-s*(t+(d x.1+wordSum d n x.2))))
        (exp ((1-s)*(t+(d x.1+wordSum d n x.2))))) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spreadMean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc,add_assoc]

theorem spread_zero (w d : ι → ℝ) (s t : ℝ) :
    spreadMean w d s 0 t = min (exp (-s*t)) (exp ((1-s)*t)) := by
  change (∑ _ : Unit, (1:ℝ) * min (exp (-s*(t+0))) (exp ((1-s)*(t+0)))) = _
  simp

theorem spread_initial_bound (w d : ι → ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    spreadMean w d s 0 t ≤ 1 := by
  rw [spread_zero]
  rcases le_total 0 t with h | h
  · exact min_le_of_left_le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs.1.le) h))
  · exact min_le_of_right_le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2.le) h))

theorem spread_tail (w d : ι → ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t, R ≤ |t| → spreadMean w d s 0 t ≤ ε := by
  refine ⟨max (-log ε / s) (-log ε / (1-s)),fun t ht => ?_⟩
  rw [spread_zero]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    have he := (div_le_iff₀ hs.1).mp (max_le_iff.mp ht).1
    apply min_le_of_left_le
    exact (exp_le_exp.mpr (show -s*t ≤ log ε by linarith)).trans_eq (exp_log hε)
  · rw [abs_of_nonpos h] at ht
    have he := (div_le_iff₀ (sub_pos.mpr hs.2)).mp (max_le_iff.mp ht).2
    apply min_le_of_right_le
    exact (exp_le_exp.mpr (show (1-s)*t ≤ log ε by linarith)).trans_eq (exp_log hε)

private theorem spread_scalar (s u : ℝ) :
    min 1 (exp u) = exp (s*u) * min (exp (-s*u)) (exp ((1-s)*u)) := by
  rw [mul_min_of_nonneg _ _ (exp_pos _).le,← exp_add,← exp_add,
    show s*u + -s*u = 0 by ring, show s*u + (1-s)*u = u by ring,exp_zero]

theorem spread_identity {p d : ι → ℝ} {s : ℝ} (hd : ∀ i, 0 < d i)
    (hP : 0 < pressure p d s) (n : ℕ) :
    overlap p d n = pressure p d s ^ n *
      spreadMean (fun i => p i * exp (s * log (d i)) / pressure p d s)
        (fun i => log (d i)) s n 0 := by
  unfold overlap spreadMean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,word_tilt_identity p (fun i => log (d i)) s hP,
    ← word_exp_log hd,zero_add,spread_scalar s,mul_assoc]

end QuantumCommon