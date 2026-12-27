import AcoTDyadic

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def stopScan (run : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    let s := stopScan run m
    if s < m then s else if run m then m else m+1

def precisionData (run : ℕ → Bool) (m : ℕ) : ℚ :=
  let s := stopScan run m
  if s < m then signalApprox s m else 1/2

def FirstHit (run : ℕ → Bool) (s : ℕ) : Prop :=
  run s = true ∧ ∀ k < s, run k = false

theorem scan_prefix {f g : ℕ → Bool} {m : ℕ} (h : ∀ k < m, f k = g k) :
    stopScan f m = stopScan g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stopScan,stopScan,ih (fun k hk => h k (by omega)),h m (by omega)]

theorem precision_prefix {f g : ℕ → Bool} {m : ℕ} (h : ∀ k < m, f k = g k) :
    precisionData f m = precisionData g m := by
  unfold precisionData
  rw [scan_prefix h]

theorem scan_silent {run : ℕ → Bool} {m : ℕ} (h : ∀ k < m, run k = false) :
    stopScan run m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [stopScan,ih (fun k hk => h k (by omega)),h m (by omega)]

theorem scan_first {run : ℕ → Bool} {s m : ℕ} (h : FirstHit run s) (hs : s < m) :
    stopScan run m = s := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : s < m
    · simp [stopScan,ih hm,hm]
    have he : m = s := by omega
    subst m
    simp [stopScan,scan_silent h.2,h.1]

theorem precision_first {run : ℕ → Bool} {s : ℕ} (h : FirstHit run s) (m : ℕ) :
    |signalReal s - (precisionData run m:ℝ)| ≤ (1/2:ℝ)^m := by
  by_cases hs : s < m
  · simpa [precisionData,scan_first h hs,hs] using signal_close s m
  have he := scan_silent (run := run) (m := m) (fun k hk => h.2 k (by omega))
  simpa [precisionData,he] using signal_tail (Nat.le_of_not_gt hs)

theorem precision_still {run : ℕ → Bool} (h : ∀ k, run k = false) (m : ℕ) :
    precisionData run m = 1/2 := by
  simp [precisionData,scan_silent (run := run) (m := m) (fun k _ => h k)]

end ArithmeticCriticalObstruction

