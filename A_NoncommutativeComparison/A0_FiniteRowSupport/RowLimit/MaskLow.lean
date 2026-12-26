import MaskProbe

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}

variable [Fintype T]

omit [Fintype T] in
theorem Character.expand (hf : Character F) (Y : Table T) (hy : Y ∈ domain X) :
    F (lift X Y hy) = ∑ a : Y.I, value F (atIndex (embed Y hy) a) :=
  hf.total _

theorem Character.low_weight (hf : Character F) {w : Weights T} (law : LowOnPositive F w)
    {v : Letter X} (hv : Accepted F v) : ∀ i, w.w i ≠ 0 → v.x i ≠ 0 := by
  apply probe_rigid
  rw [← law _ (probe_strict v),hf.accepted_probe hv]

theorem Character.low_letter (hf : Character F) {w : Weights T}
    (law : LowOnPositive F w) (v : Letter X) :
    value F v = if Accepted F v then exp (meanLog w v.x) else 0 := by
  rw [hf.factor v]
  split
  next h =>
    unfold Accepted at h
    rw [h,one_mul,← fill_mean w v,← law _ (fill_strict v),
      Real.exp_log (hf.value_pos _ (fill_strict v))]
  next h => rw [hf.rejected h,zero_mul]

theorem Character.low_complete (hf : Character F) (hm : Smaller F) :
    ∃ m : Mask T, upward X m.C ∧ ∀ Y (hy : Y ∈ domain X),
      F (lift X Y hy) = low m Y := by
  obtain ⟨w,law⟩ := hf.interior_low hm
  obtain ⟨v,hv,p⟩ := hf.least
  let m : Mask T := ⟨w,{i | v.x i ≠ 0},hf.low_weight law hv⟩
  refine ⟨m,fun i hi j h => v.inc i j h hi,fun Y hy => ?_⟩
  rw [hf.expand,low]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq : Accepted F (atIndex (embed Y hy) a) ↔ seen m Y a := by
    rw [p]
    exact ⟨fun h i hi => lt_of_le_of_ne (Y.nonneg i a) (h i hi).symm,
      fun h i hi => (h i hi).ne'⟩
  rw [hf.low_letter law,RowSpectrum.mass]
  split
  next h => rw [ite_eq_left (eq.mp h)]; rfl
  next h => rw [ite_eq_right (mt eq.mpr h)]

end RowMask

#print axioms RowMask.Character.low_complete
