import SpinRecurrence
import SpinFactor

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 1200000

variable {c s : ℝ} {h i j : ℕ}

theorem log_wave (hc : 0 < c) (hs : 0 < s) (hh : 0 < h) (hj : j ≤ h)
    (hr : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t) :
    log (waveCoeff c s h j i) =
      ((h:ℝ)-j)*log c + j*log s + (∑ t ∈ Finset.range i, log (stepRatio c s h j t)) -
        logCount h i := by
  induction i with
  | zero =>
    rw [wave_zero,log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hj]
    simp [logCount]
  | succ i ih =>
    have hri : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t := fun t ht => hr t (by omega)
    have hp := wave_positive hc hs hh hri
    have hq := hr i (by omega)
    rw [wave_succ hh hp.ne',log_div (by positivity) (by positivity),
      log_mul (by positivity) hp.ne',log_mul (by positivity) hq.ne',ih hri,Finset.sum_range_succ,
      logCount,logCount,Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero i),Nat.cast_succ]
    ring

theorem log_binomial (hi : i ≤ h) : log (h.choose i:ℝ) =
    log (h.factorial:ℝ) - log (i.factorial:ℝ) - log ((h-i).factorial:ℝ) := by
  have e := congrArg (fun n : ℕ => log (n:ℝ)) (Nat.choose_mul_factorial_mul_factorial hi)
  have f (n : ℕ) : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h₁ : 0 < (h.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  simp only [Nat.cast_mul,log_mul (mul_pos h₁ (f i)).ne' (f (h-i)).ne',
    log_mul h₁.ne' (f i).ne'] at e
  linarith only [e]

theorem log_entry_exact (hc : 0 < c) (hs : 0 < s) (hh : 0 < h) (hi : i ≤ h) (hj : j ≤ h)
    (hr : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t) :
    log (AngleCircle.entry c s h i j) =
      (log (h.choose j:ℝ)-log (h.choose i:ℝ))/2 +
      ((h:ℝ)-j)*log c + (j:ℝ)*log s + (i:ℝ)*log h - log (i.factorial:ℝ) +
      ∑ t ∈ Finset.range i, log (stepRatio c s h j t) := by
  have x : 0 < (h.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have y : 0 < (h.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  change log (AngleCircle.normFactor h i j * waveCoeff c s h j i) = _
  rw [log_mul (AngleCircle.normFactor_pos hi hj).ne' (wave_positive hc hs hh hr).ne',
    log_wave hc hs hh hj hr,AngleCircle.normFactor,log_sqrt (by positivity),log_div y.ne' x.ne',
    logCount]
  ring

theorem log_entry_count (hc : 0 < c) (hs : 0 < s) (hh : 0 < h) (hi : i ≤ h) (hj : j ≤ h)
    (hr : ∀ t : ℕ, t < i → 0 < stepRatio c s h j t) :
    log (AngleCircle.entry c s h i j) =
      ((h:ℝ)-j)*log c + j*log s + (∑ u ∈ Finset.range i, log (stepRatio c s h j u)) -
        (logCount h i - logCount h (h-i) + logCount h j + logCount h (h-j))/2 := by
  rw [log_entry_exact hc hs hh hi hj hr,log_binomial hj,log_binomial hi]
  simp only [logCount,Nat.cast_sub hi,Nat.cast_sub hj]
  ring

end SpinLattice
