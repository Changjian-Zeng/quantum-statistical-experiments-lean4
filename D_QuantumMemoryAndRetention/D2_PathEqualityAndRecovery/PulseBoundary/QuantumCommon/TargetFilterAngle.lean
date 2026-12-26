import QuantumCommon.TargetFilterRect
import QuantumCommon.TargetFloor

/-! Filtered overlaps in a common physical output block. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {h m : ℕ} {c s A B E t u p q : ℝ}

private theorem filtered_coordinates (U : Matrix F (Fin (h+1)) ℂ)
    (S : Finset ℕ) (P : Matrix F F ℂ) (x : F → ℂ)
    (hx : (U * Uᴴ) *ᵥ x = x) (hp : P * U = U * targetMask h S) :
    ∃ z, U *ᵥ z = P *ᵥ x ∧ ∀ i, z i ≠ 0 → i.val ∈ S := by
  refine ⟨targetMask h S *ᵥ (Uᴴ *ᵥ x), ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← hp, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hx]
  · intro i hi
    by_contra hn
    exact hi (by rw [targetMask, Matrix.mulVec_diagonal, ite_eq_right hn, zero_mul])

theorem target_filter_pair (U V : Matrix F (Fin (h+1)) ℂ) (S T : Finset ℕ)
    (P Q : Matrix F F ℂ) (x y : F → ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (huv : Uᴴ * V = spinMatrix c s h)
    (hx : (U * Uᴴ) *ᵥ x = x) (hy : (V * Vᴴ) *ᵥ y = y)
    (hp : P * U = U * targetMask h S) (hq : Q * V = V * targetMask h T)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hS : ∀ i ∈ S, (i:ℝ) ≤ t) (hT : ∀ j ∈ T, (j:ℝ) ≤ u)
    (hk : (targetFilter c s A B)ᴴ * targetFilter c s A B ≤
      (exp (-2*E) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    waveReal (P *ᵥ x) (Q *ᵥ y) ≤
      exp (A*t+B*u-E*h) * (waveNorm (P *ᵥ x) * waveNorm (Q *ᵥ y)) := by
  obtain ⟨v,hv',hvS⟩ := filtered_coordinates U S P x hx hp
  obtain ⟨w,hw',hwT⟩ := filtered_coordinates V T Q y hy hq
  rw [← hv', ← hw', target_isometry_norm _ hu, target_isometry_norm _ hv,
    waveReal, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, huv]
  exact target_filter_rectangle v w ha hb (fun i hi => hS _ (hvS i hi))
    (fun j hj => hT _ (hwT j hj)) hk

variable (hu : c^2+s^2=1) (b : Fin (m/2+1)) (x y : spinSpace m → ℂ)
    (hx : (spinSeat m b * (spinSeat m b)ᴴ) *ᵥ x = x)
    (hy : (spinSeat m b * (spinSeat m b)ᴴ) *ᵥ y = y)
    (hp : 0 < spinSlope p) (hq : 0 < spinSlope q)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : (targetFilter c s A B)ᴴ * targetFilter c s A B ≤
      (exp (-2*E) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

include hu hx hy hp hq ha hb hk

theorem target_filter_angle (t u : ℝ) (P Q : Matrix (spinSpace m) (spinSpace m) ℂ)
    (S T : Finset ℕ)
    (hP : P * ((1 : Matrix (spinSpace m) (spinSpace m) ℂ) * spinSeat m b) =
      ((1 : Matrix (spinSpace m) (spinSpace m) ℂ) * spinSeat m b) * targetMask (m-2*b.val) S)
    (hQ : Q * (spinTurn c s m * spinSeat m b) =
      (spinTurn c s m * spinSeat m b) * targetMask (m-2*b.val) T)
    (hS : S ⊆ targetSlots p m (fun e => e ≤ t) b)
    (hT : T ⊆ targetSlots q m (fun e => e ≤ u) b) :
    waveReal (P *ᵥ x) (Q *ᵥ y) ≤
      exp (A*targetReach p m b t + B*targetReach q m b u - E*(m-2*b.val:ℕ)) *
        (waveNorm (P *ᵥ x) * waveNorm (Q *ᵥ y)) := by
  refine target_filter_pair ((1 : Matrix (spinSpace m) (spinSpace m) ℂ) * spinSeat m b)
    (spinTurn c s m * spinSeat m b) S T P Q x y (target_unit 1 (by simp) b)
    (target_unit _ (spin_turn_unit m hu) b) ?_ ?_ ?_ hP hQ ha hb ?_ ?_ hk
  · rw [Matrix.one_mul, spinTurn, spin_seat_action, ← Matrix.mul_assoc,
      spin_seat_unit, Matrix.one_mul]
  · rw [Matrix.one_mul, hx]
  · change targetProj (spinTurn c s m) b *ᵥ y = y
    rw [target_turn m hu, hy]
  · exact fun i hi => (target_reach_iff b hp i).mp ((target_slots_mem p _ b i).mp (hS hi)).2
  · exact fun i hi => (target_reach_iff b hq i).mp ((target_slots_mem q _ b i).mp (hT hi)).2

theorem target_filter_below (t u : ℝ) :
    let X := waveBelow 1 (targetEnergy p m) t *ᵥ x
    let Y := waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y
    waveReal X Y ≤ exp (A*targetReach p m b t + B*targetReach q m b u - E*(m-2*b.val:ℕ)) *
      (waveNorm X * waveNorm Y) :=
  target_filter_angle hu b x y hx hy hp hq ha hb hk t u _ _ _ _
    (target_below 1 (by simp) p b t) (target_below _ (spin_turn_unit m hu) q b u)
    (Finset.Subset.refl _) (Finset.Subset.refl _)

theorem target_filter_band (a t u : ℝ) :
    let X := waveBand 1 (targetEnergy p m) a t *ᵥ x
    let Y := waveBelow (spinTurn c s m) (targetEnergy q m) u *ᵥ y
    waveReal X Y ≤ exp (A*targetReach p m b t + B*targetReach q m b u - E*(m-2*b.val:ℕ)) *
      (waveNorm X * waveNorm Y) :=
  target_filter_angle hu b x y hx hy hp hq ha hb hk t u _ _ _ _
    (target_band 1 (by simp) p b a t) (target_below _ (spin_turn_unit m hu) q b u)
    (target_slots_mono p b (fun _ he => he.2)) (Finset.Subset.refl _)

theorem target_filter_slice (t z u w : ℝ) (l j : ℕ) :
    let X := waveSlice 1 (targetEnergy p m) t z l *ᵥ x
    let Y := waveSlice (spinTurn c s m) (targetEnergy q m) u w j *ᵥ y
    waveReal X Y ≤ exp (A*targetReach p m b (t+l) + B*targetReach q m b (u+j) -
      E*(m-2*b.val:ℕ)) * (waveNorm X * waveNorm Y) :=
  target_filter_angle hu b x y hx hy hp hq ha hb hk (t+l) (u+j) _ _ _ _
    (target_slice 1 (by simp) p b t z l) (target_slice _ (spin_turn_unit m hu) q b u w j)
    (target_slice_subset p b t z l) (target_slice_subset q b u w j)

end QuantumCommon
