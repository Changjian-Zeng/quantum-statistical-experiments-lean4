import QuantumCommon.JdActEndpoint

/-! Exact feasibility at zero storage. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
set_option maxHeartbeats 1600000

variable {n i u P b : ℕ}

/-- When no failures can be stored, every nonempty step must be an exchange. -/
theorem jdNoCache_bounds (t : JdTree P 0 n i u) :
    ∃ k : ℕ, u ≤ k*P ∧ k*P ≤ n := by
  induction t with
  | empty => exact ⟨0, by simp, by simp⟩
  | exchange hn _ ih =>
    obtain ⟨k,hu,hk⟩ := ih
    refine ⟨k+1, ?_, ?_⟩ <;> rw [Nat.succ_mul] <;> omega
  | read hi => omega

/-- Exact count, including zero demand and the degenerate zero packet. -/
theorem jdNoCache_iff :
    JdTree P 0 n 0 u ↔ ∃ k : ℕ, u ≤ k*P ∧ k*P ≤ n := by
  refine ⟨jdNoCache_bounds, ?_⟩
  rintro ⟨k,hu,hk⟩
  induction k generalizing u n with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero] at hu
    subst u
    exact .empty
  | succ k ih =>
    rw [Nat.succ_mul] at hu hk
    exact .exchange (by omega) (ih (by omega) (by omega))

/-- In each positive demand band one must pay for exactly the next whole packet. -/
theorem jdNoCache_band (hl : b*P < u) (hu : u ≤ (b+1)*P) :
    JdTree P 0 n 0 u ↔ (b+1)*P ≤ n := by
  rw [jdNoCache_iff]
  constructor
  · rintro ⟨k,hk,hn⟩
    have h : b < k := lt_of_not_ge fun he =>
      (not_lt_of_ge (hk.trans (Nat.mul_le_mul_right P he))) hl
    exact (Nat.mul_le_mul_right P h).trans hn
  · exact fun hn => ⟨b+1,hu,hn⟩

/-- At equal input and output counts, the tree criterion is divisibility. -/
theorem jdNoCache_equal :
    JdTree P 0 n 0 n ↔ P ∣ n := by
  rw [jdNoCache_iff]
  constructor
  · rintro ⟨k,hu,hk⟩
    exact ⟨k,(le_antisymm hu hk).trans (Nat.mul_comm k P)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k, (Nat.mul_comm P k).le, (Nat.mul_comm k P).le⟩

/-- The positive-storage lower bound fails even beyond the first packet. -/
theorem jdNoCache_four :
    JdTree 2 0 4 0 4 ∧ 1*2 < 4 ∧ 4 ≤ (1+1)*2 ∧ ¬ (4+2-1+(1+1)*0 ≤ 4+0) :=
  ⟨jdNoCache_iff.mpr ⟨2, le_rfl, le_rfl⟩, by decide⟩

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {R : Fin 2 → Sq K}
  {a : ℕ}

/-- An arbitrary input length allows this many whole packets, without any read. -/
theorem jdNoCache_packets (hz : ∀ j, (Z j).trace = 1)
    (hb : JdGoal (fcBlock Z a) R (fcBlock Y b) P 0 P) (n : ℕ) :
    plainBlocks Z Y n ((n / (P*a)) * (P*b)) :=
  exact_trans (discard_power Z hz (Nat.div_mul_le_self n (P*a)))
    (jdAct_noStorage hb (n / (P*a)))

/-- At every packet multiple the exact endpoint is attained, including length
    zero. No conclusion at intermediate lengths is needed for this statement. -/
theorem jdNoCache_endpoint (ha : 0 < a)
    (hb : JdGoal (fcBlock Z a) R (fcBlock Y b) P 0 P) (k : ℕ) :
    plainBlocks Z Y (k*(P*a)) ⌊((b:ℝ) / a) * (k*(P*a) : ℕ)⌋₊ := by
  have he : ((b:ℝ) / a) * (k*(P*a) : ℕ) = ((k*(P*b) : ℕ) : ℝ) := by
    have h : (a:ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
    push_cast
    field_simp
  rw [he,Nat.floor_natCast]
  exact jdAct_noStorage hb k

end QuantumCommon
