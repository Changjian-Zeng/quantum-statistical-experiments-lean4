import QuantumCommon.JdDelivery

/-! Exact endpoints that require no asymptotic extrapolation. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
set_option maxHeartbeats 1800000

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {R : Fin 2 → Sq K}
  {a b P M : ℕ}

/-- With empty storage the exchange needs only unread inputs. Repetition has
    no extra input cost and uses no read hypothesis. -/
theorem jdAct_noStorage (hb : JdGoal (fcBlock Z a) R (fcBlock Y b) P 0 P) (k : ℕ) :
    plainBlocks Z Y (k*(P*a)) (k*(P*b)) := by
  have he := exact_power (jdFlatten hb) k
  unfold plainBlocks
  simp only [tensor_flatten _ k (P*a), tensor_flatten _ k (P*b)]
  exact (common_relabel_iff (flatWord I k (P*a)) (flatWord J k (P*b)) _ _).mp he

/-- A one-output block can be repeated at its exact rate for every length. -/
theorem jdAct_oneFloor {d : ℕ} (hd : 0 < d) (hz : ∀ i, (Z i).trace = 1)
    (h : plainBlocks Z Y d 1) (n : ℕ) :
    plainBlocks Z Y n ⌊(1 / (d:ℝ)) * n⌋₊ := by
  let k := ⌊(1 / (d:ℝ)) * n⌋₊
  have hk : k*d ≤ n := by
    have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
    have hf : (k:ℝ) ≤ 1 / (d:ℝ) * n := Nat.floor_le (by positivity)
    rw [div_mul_eq_mul_div, one_mul] at hf
    exact_mod_cast (le_div_iff₀ hd').mp hf
  have he := exact_power h k
  have hh : plainBlocks Z Y (k*d) (k*1) := by
    unfold plainBlocks
    simp only [tensor_flatten _ k d, tensor_flatten _ k 1]
    exact (common_relabel_iff (flatWord I k d) (flatWord J k 1) _ _).mp he
  rw [Nat.mul_one] at hh
  exact exact_trans (discard_power Z hz hk) hh

/-- The unit exchange and the unit target block remove both the fixed
    overhead and any output rounding loss. The claim includes length zero. -/
theorem jdAct_unitEndpoint (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : ∀ i, IsQuantumState (R i))
    (hs : JdRead (fcBlock Z a) (fcBlock Y 1) R)
    (hb : JdGoal (fcBlock Z a) R (fcBlock Y 1) 1 M 1)
    (ha : 0 < a) (n : ℕ) :
    plainBlocks Z Y n ⌊(1 / ((a:ℝ) * (M+1))) * n⌋₊ := by
  have he : plainBlocks Z Y (a*(M+1)) 1 := by
    simpa only [Nat.one_mul, Nat.add_sub_cancel, Nat.add_comm 1 M,
      Nat.mul_comm (M+1) a] using jdPlain hz hy hr hs hb Nat.one_pos 1
  simpa only [Nat.cast_mul, Nat.cast_succ] using
    jdAct_oneFloor (Nat.mul_pos ha (Nat.succ_pos M)) (fun i => (hz i).2) he n

end QuantumCommon
