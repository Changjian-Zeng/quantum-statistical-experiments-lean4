import QuantumCommon.TargetAngles
import QuantumCommon.TargetGeometric

/-! A single pair of lower half-lines controls every rectangle below its endpoints. -/
noncomputable section
namespace QuantumCommon
open Real

def targetLowerMass (p q c s : ℝ) (m : ℕ) (b : Fin (m/2+1)) (t u : ℝ) :=
  targetMass c s (m-2*b.val)
    (targetSlots p m (fun e => e ≤ t) b) (targetSlots q m (fun e => e ≤ u) b)

variable {m : ℕ} (p q c s : ℝ) (b : Fin (m/2+1))

theorem target_slots_mono {H K : ℝ → Prop} [DecidablePred H] [DecidablePred K]
    (h : ∀ e, H e → K e) :
    targetSlots p m H b ⊆ targetSlots p m K b := by
  intro i hi
  obtain ⟨h₁, h₂⟩ := (target_slots_mem p H b i).mp hi
  exact (target_slots_mem p K b i).mpr ⟨h₁, h _ h₂⟩

theorem target_lower_mono {a t u v : ℝ} (ha : a ≤ t) (hu : u ≤ v) :
    targetLowerMass p q c s m b a u ≤ targetLowerMass p q c s m b t v :=
  target_mass_mono _ _ _ (target_slots_mono p b (fun _ he => he.trans ha))
    (target_slots_mono q b (fun _ he => he.trans hu))

theorem target_slice_subset (t z : ℝ) (l : ℕ) :
    targetSliceSlots p m t z l b ⊆ targetSlots p m (fun e => e ≤ t+l) b := by
  unfold targetSliceSlots
  let := targetSliceDec t z l
  apply target_slots_mono
  intro e he
  cases l with
  | zero => simpa only [Nat.cast_zero, add_zero] using (show e ≤ t from he)
  | succ j =>
    rw [Nat.cast_succ, ← add_assoc]
    change min z (t+j) < e ∧ e ≤ min z (t+j+1) at he
    exact he.2.trans (min_le_right _ _)

theorem target_slice_mass (t z u w : ℝ) (l j : ℕ) :
    targetMass c s (m-2*b.val) (targetSliceSlots p m t z l b)
      (targetSliceSlots q m u w j b) ≤ targetLowerMass p q c s m b (t+l) (u+j) :=
  target_mass_mono _ _ _ (target_slice_subset p b t z l) (target_slice_subset q b u w j)

theorem target_band_mass (a t u : ℝ) :
    targetMass c s (m-2*b.val) (targetSlots p m (fun e => a < e ∧ e ≤ t) b)
      (targetSlots q m (fun e => e ≤ u) b) ≤ targetLowerMass p q c s m b t u :=
  target_mass_mono _ _ _ (target_slots_mono p b (fun _ he => he.2)) (Finset.Subset.refl _)

theorem target_envelope {a d w t u C : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : 1 ≤ w)
    (hp : d ≤ spinSlope p) (hq : d ≤ spinSlope q)
    (hm : ∀ i ≤ m-2*b.val, spinEnergy p m b.val + spinSlope p*i ≤ t →
      ∀ j ≤ m-2*b.val, spinEnergy q m b.val + spinSlope q*j ≤ u →
      |spinEntry c s (m-2*b.val) i j| ≤
        C * exp (-a * (t-(spinEnergy p m b.val+spinSlope p*i)) / w) *
          exp (-a * (u-(spinEnergy q m b.val+spinSlope q*j)) / w)) :
    targetLowerMass p q c s m b t u ≤ (C * (w * (1 + 1 / (2*a*d))))^2 := by
  refine target_mass_linear ha hd hw hp hq (E := spinEnergy p m b.val)
    (F := spinEnergy q m b.val) (t := t) (u := u) ?_ ?_ ?_
  · exact fun i hi => ((target_slots_mem p _ b i).mp hi).2
  · exact fun j hj => ((target_slots_mem q _ b j).mp hj).2
  · intro i hi j hj
    obtain ⟨h₁,h₂⟩ := (target_slots_mem p _ b i).mp hi
    obtain ⟨h₃,h₄⟩ := (target_slots_mem q _ b j).mp hj
    exact hm i h₁ h₂ j h₃ h₄

end QuantumCommon
