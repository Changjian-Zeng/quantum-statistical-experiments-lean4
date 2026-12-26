import QuantumCommon.TargetBlocks
import QuantumCommon.EnergyTarget
import QuantumCommon.WaveSlices

/-! Energy predicates as column masks on the rotated spin blocks. -/
noncomputable section
namespace QuantumCommon
open Matrix

def targetEnergy (p : ℝ) (m : ℕ) (x : spinSpace m) : ℝ :=
  spinEnergy p m x.1.val + spinSlope p * x.2.val

def targetSlots (p : ℝ) (m : ℕ) (H : ℝ → Prop) [DecidablePred H]
    (b : Fin (m/2+1)) : Finset ℕ :=
  (Finset.range (m-2*b.val+1)).filter fun i => H (spinEnergy p m b.val + spinSlope p * i)

/-- The initial half-line includes its endpoint. Later slices are open on the left. -/
def targetSlice (t z : ℝ) : ℕ → ℝ → Prop
  | 0 => fun x => x ≤ t
  | j+1 => fun x => min z (t+j) < x ∧ x ≤ min z (t+j+1)

abbrev targetSliceDec (t z : ℝ) (j : ℕ) : DecidablePred (targetSlice t z j) := by
  intro x
  cases j <;> unfold targetSlice <;> infer_instance

variable {m : ℕ} (W : Matrix (spinSpace m) (spinSpace m) ℂ) (hW : Wᴴ * W = 1)
    (p : ℝ) (H : ℝ → Prop) [DecidablePred H] (b : Fin (m/2+1))

theorem target_slots_mem (i : ℕ) :
    i ∈ targetSlots p m H b ↔
      i ≤ m-2*b.val ∧ H (spinEnergy p m b.val + spinSlope p * i) := by
  rw [targetSlots, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

include hW

theorem target_columns :
    (W * diagonal (fun x => if H (targetEnergy p m x) then (1 : ℂ) else 0) * Wᴴ) *
      (W * spinSeat m b) =
    (W * spinSeat m b) * diagonal (fun i : Fin (m-2*b.val+1) =>
      if i.val ∈ targetSlots p m H b then (1 : ℂ) else 0) := by
  rw [target_diagonal W hW]
  congr 2
  funext i
  simp only [target_slots_mem, Nat.le_of_lt_succ i.isLt, true_and, targetEnergy]
  split <;> rename_i hh
  · exact ite_eq_left hh
  · exact ite_eq_right hh

theorem target_below (t : ℝ) :
    waveBelow W (targetEnergy p m) t * (W * spinSeat m b) =
    (W * spinSeat m b) * diagonal (fun i : Fin (m-2*b.val+1) =>
      if i.val ∈ targetSlots p m (fun x => x ≤ t) b then (1 : ℂ) else 0) :=
  target_columns W hW p (fun x => x ≤ t) b

theorem target_band (a t : ℝ) :
    waveBand W (targetEnergy p m) a t * (W * spinSeat m b) =
    (W * spinSeat m b) * diagonal (fun i : Fin (m-2*b.val+1) =>
      if i.val ∈ targetSlots p m (fun x => a < x ∧ x ≤ t) b then (1 : ℂ) else 0) :=
  target_columns W hW p (fun x => a < x ∧ x ≤ t) b

theorem target_slice (t z : ℝ) (j : ℕ) :
    waveSlice W (targetEnergy p m) t z j * (W * spinSeat m b) =
    (W * spinSeat m b) * diagonal (fun i : Fin (m-2*b.val+1) =>
      if i.val ∈ @targetSlots p m (targetSlice t z j) (targetSliceDec t z j) b then (1 : ℂ) else 0) := by
  cases j with
  | zero => exact target_below W hW p b t
  | succ j => exact target_band W hW p b (min z (t+j)) (min z (t+j+1))

/-- The complement of the lower half-line has a strict lower threshold. -/
theorem target_above (t : ℝ) :
    (1 - waveBelow W (targetEnergy p m) t) * (W * spinSeat m b) =
    (W * spinSeat m b) * diagonal (fun i : Fin (m-2*b.val+1) =>
      if i.val ∈ targetSlots p m (fun x => t < x) b then (1 : ℂ) else 0) := by
  rw [Matrix.sub_mul, Matrix.one_mul, target_below W hW]
  let U := W * spinSeat m b
  have hs (D : Matrix (Fin (m-2*b.val+1)) (Fin (m-2*b.val+1)) ℂ) :
      U - U * D = U * (1 - D) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hs, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 2
  funext i
  simp only [target_slots_mem, Nat.le_of_lt_succ i.isLt, true_and]
  split <;> rename_i h
  · simp [h.not_gt]
  · simp [not_le.mp h]

end QuantumCommon
