import GroupLocality

noncomputable section
namespace GroupScales
open Real

def gapFactor (c : ℝ) : ℝ := min 1 c / 2

def scaleStart (c ε β C k b : ℝ) : ℝ :=
  max (max 1 (2/ε) / log 2) ((k+b+1+log ((C+1)/gapFactor c) / log 2) / β)

theorem gap_factor_bounds {c : ℝ} (hc : 0 < c) :
    0 < gapFactor c ∧ gapFactor c ≤ 1 := by
  unfold gapFactor
  constructor
  · positivity
  linarith [min_le_left 1 c]

theorem scale_start_pos (c ε β C k b : ℝ) : 0 < scaleStart c ε β C k b := by
  have h : 0 < log 2 := log_pos (by norm_num)
  exact lt_of_lt_of_le (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h)
    (le_max_left _ _)

variable {N d ε β C k b c : ℝ}

theorem scale_initial (hn : 1 ≤ N) (he : 0 < ε)
    (hd : scaleStart c ε β C k b * log (N+1) ≤ d) : 1 ≤ d ∧ 2 ≤ ε*d := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have e : log 2 ≤ log (N+1) := log_le_log (by norm_num) (by linarith)
  have q : max 1 (2/ε) ≤ d := by
    calc
      _ = max 1 (2/ε) / log 2 * log 2 := (div_mul_cancel₀ _ h.ne').symm
      _ ≤ scaleStart c ε β C k b * log (N+1) := mul_le_mul (le_max_left _ _) e h.le
        (scale_start_pos _ _ _ _ _ _).le
      _ ≤ d := hd
  exact ⟨(max_le_iff.mp q).1,(div_le_iff₀' he).mp (max_le_iff.mp q).2⟩

theorem scale_rounding (hn : 1 ≤ N) (he : 0 < ε)
    (hd : scaleStart c ε β C k b * log (N+1) ≤ d) :
    0 < ⌊ε*d⌋₊ ∧ (ε/2)*d ≤ (⌊ε*d⌋₊ : ℝ) ∧ (⌊ε*d⌋₊ : ℝ) ≤ ε*d := by
  have h := (scale_initial hn he hd).2
  have l : 0 ≤ ε*d := by linarith
  exact ⟨Nat.floor_pos.mpr (by linarith),by linarith [Nat.lt_floor_add_one (ε*d)],Nat.floor_le l⟩

theorem scale_log_bound (hn : 1 ≤ N) (hc : 0 < c) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart c ε β C k b * log (N+1) ≤ d) :
    (k+b+1)*log (N+1) + log ((C+1)/gapFactor c) ≤ β*d := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have e : log 2 ≤ log (N+1) := log_le_log (by norm_num) (by linarith)
  have hL : 1 ≤ (C+1)/gapFactor c := by
    rw [le_div_iff₀ (gap_factor_bounds hc).1]
    linarith [(gap_factor_bounds hc).2]
  have z : log ((C+1)/gapFactor c) ≤ log ((C+1)/gapFactor c)/log 2 * log (N+1) := by
    exact le_trans (div_mul_cancel₀ _ h.ne').symm.le
      (mul_le_mul_of_nonneg_left e (div_nonneg (log_nonneg hL) h.le))
  have u : (k+b+1+log ((C+1)/gapFactor c)/log 2)/β * log (N+1) ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.le.trans e)).trans hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at u
  linarith only [u,z]

end GroupScales
