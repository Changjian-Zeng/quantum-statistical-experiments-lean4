import QuantumCommon.TargetMass

/-! Angular bounds for the true lower half-lines, slices, and clipped bands. -/
noncomputable section
namespace QuantumCommon
open Matrix

def targetSliceSlots (p : ℝ) (m : ℕ) (t z : ℝ) (j : ℕ) (b : Fin (m/2+1)) :=
  @targetSlots p m (targetSlice t z j) (targetSliceDec t z j) b

variable {m : ℕ} {c s : ℝ} (hu : c^2+s^2 = 1) (b : Fin (m/2+1))
    (x y : spinSpace m → ℂ)
    (hx : (spinSeat m b * (spinSeat m b)ᴴ) *ᵥ x = x)
    (hy : (spinSeat m b * (spinSeat m b)ᴴ) *ᵥ y = y)
    {L p q : ℝ}

include hu hx hy

theorem target_angle (P Q : Matrix (spinSpace m) (spinSpace m) ℂ) (S T : Finset ℕ)
    (hp : P * ((1 : Matrix (spinSpace m) (spinSpace m) ℂ) * spinSeat m b) = ((1 : Matrix (spinSpace m) (spinSpace m) ℂ) * spinSeat m b) * targetMask (m-2*b.val) S)
    (hq : Q * (spinTurn c s m * spinSeat m b) =
      (spinTurn c s m * spinSeat m b) * targetMask (m-2*b.val) T)
    (hm : targetMass c s (m-2*b.val) S T ≤ L^2) (hl : 0 ≤ L) :
    waveReal (P *ᵥ x) (Q *ᵥ y) ≤ L * (waveNorm (P *ᵥ x) * waveNorm (Q *ᵥ y)) := by
  refine target_mass_bound ((1 : Matrix (spinSpace m) (spinSpace m) ℂ) * spinSeat m b) (spinTurn c s m * spinSeat m b) S T P Q x y
    (target_unit 1 (by simp) b) (target_unit _ (spin_turn_unit m hu) b) ?_ ?_ ?_ hp hq hm hl
  · rw [Matrix.one_mul, spinTurn, spin_seat_action, ← Matrix.mul_assoc,
      spin_seat_unit, Matrix.one_mul]
  · rw [Matrix.one_mul, hx]
  · change targetProj (spinTurn c s m) b *ᵥ y = y
    rw [target_turn m hu, hy]

theorem target_slice_angle (t z u w : ℝ) (l j : ℕ)
    (hm : targetMass c s (m-2*b.val)
      (targetSliceSlots p m t z l b) (targetSliceSlots q m u w j b) ≤ L^2)
    (hl : 0 ≤ L) :
    waveReal (waveSlice 1 (targetEnergy p m) t z l *ᵥ x)
      (waveSlice (spinTurn c s m) (targetEnergy q m) u w j *ᵥ y) ≤
    L * (waveNorm (waveSlice 1 (targetEnergy p m) t z l *ᵥ x) *
      waveNorm (waveSlice (spinTurn c s m) (targetEnergy q m) u w j *ᵥ y)) :=
  target_angle hu b x y hx hy _ _ _ _
    (target_slice 1 (by simp) p b t z l)
    (target_slice _ (spin_turn_unit m hu) q b u w j) hm hl

theorem target_below_angle (t u : ℝ)
    (hm : targetMass c s (m-2*b.val)
      (targetSlots p m (fun e => e ≤ t) b) (targetSlots q m (fun e => e ≤ u) b) ≤ L^2)
    (hl : 0 ≤ L) :
    waveReal (waveBelow 1 (targetEnergy p m) t *ᵥ x)
      (waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y) ≤
    L * (waveNorm (waveBelow 1 (targetEnergy p m) t *ᵥ x) *
      waveNorm (waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y)) :=
  target_angle hu b x y hx hy _ _ _ _
    (target_below 1 (by simp) p b t)
    (target_below _ (spin_turn_unit m hu) q b u) hm hl

theorem target_band_below_angle (a t u : ℝ)
    (hm : targetMass c s (m-2*b.val)
      (targetSlots p m (fun e => a < e ∧ e ≤ t) b) (targetSlots q m (fun e => e ≤ u) b) ≤ L^2)
    (hl : 0 ≤ L) :
    waveReal (waveBand 1 (targetEnergy p m) a t *ᵥ x)
      (waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y) ≤
    L * (waveNorm (waveBand 1 (targetEnergy p m) a t *ᵥ x) *
      waveNorm (waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y)) :=
  target_angle hu b x y hx hy _ _ _ _
    (target_band 1 (by simp) p b a t)
    (target_below _ (spin_turn_unit m hu) q b u) hm hl

end QuantumCommon
