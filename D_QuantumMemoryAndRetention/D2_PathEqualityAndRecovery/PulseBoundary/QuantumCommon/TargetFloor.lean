import QuantumCommon.TargetCorner

/-! Rounding a continuous threshold in units of the spectral slope. -/
noncomputable section
namespace QuantumCommon
open Real

def targetReach (p : ℝ) (m : ℕ) (b : Fin (m/2+1)) (t : ℝ) :=
  (t - spinEnergy p m b.val) / spinSlope p

def targetGapReal (c s : ℝ) (h : ℕ) (x y γ : ℝ) : Prop :=
  c * √x ≤ s * √((h:ℝ)-x) ∧ (h:ℝ)*γ^2 ≤ (s*√((h:ℝ)-x)-c*√x)^2-y

variable {h m : ℕ} {p q c s γ t u x y : ℝ} (b : Fin (m/2+1))

theorem target_reach_iff (hp : 0 < spinSlope p) (i : ℕ) :
    spinEnergy p m b.val + spinSlope p * i ≤ t ↔ (i:ℝ) ≤ targetReach p m b t := by
  rw [targetReach, le_div_iff₀ hp, mul_comm (i:ℝ), le_sub_iff_add_le, add_comm]

theorem target_reach_round (hp : 0 < spinSlope p) (hx : 0 ≤ targetReach p m b t) :
    let i := ⌊targetReach p m b t⌋₊
    t-spinSlope p < spinEnergy p m b.val + spinSlope p*i ∧
      spinEnergy p m b.val + spinSlope p*i ≤ t := by
  intro i
  refine ⟨?_, (target_reach_iff b hp i).mpr (Nat.floor_le hx)⟩
  have h₁ := Nat.lt_floor_add_one (targetReach p m b t)
  change (t-spinEnergy p m b.val)/spinSlope p < (i:ℝ)+1 at h₁
  linarith only [(div_lt_iff₀ hp).mp h₁]

theorem target_gap_round (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : x ≤ h)
    (hγ : 0 < γ) (hg : targetGapReal c s h x y γ) :
    targetGap c s h ⌊x⌋₊ ⌊y⌋₊ γ := by
  have hk : ⌊x⌋₊ ≤ h := by exact_mod_cast (Nat.floor_le hx).trans hh
  have h₁ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le hx)) hc.le
  have h₂ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (sub_le_sub_left (Nat.floor_le hx) (h:ℝ))) hs.le
  exact target_gap_scaled hu hk hγ (h₁.trans (hg.1.trans h₂))
    (hg.2.trans (sub_le_sub (pow_le_pow_left₀ (sub_nonneg.mpr hg.1)
      (sub_le_sub h₂ h₁) 2) (Nat.floor_le hy)))

theorem target_reach_empty (c s : ℝ) (hp : 0 < spinSlope p) (hq : 0 < spinSlope q)
    (he : targetReach p m b t < 0 ∨ targetReach q m b u < 0) :
    targetLowerMass p q c s m b t u = 0 := by
  unfold targetLowerMass targetMass
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  apply ite_eq_right
  intro h
  rcases he with h'|h'
  · exact h'.not_ge ((Nat.cast_nonneg i.val).trans ((target_reach_iff b hp i.val).mp
      ((target_slots_mem p _ b i.val).mp h.1).2))
  · exact h'.not_ge ((Nat.cast_nonneg j.val).trans ((target_reach_iff b hq j.val).mp
      ((target_slots_mem q _ b j.val).mp h.2).2))

theorem target_floor_mass (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hp : 0 < spinSlope p) (hq : 0 < spinSlope q) (hγ : 0 < γ)
    (hx : targetReach p m b t ≤ ((m-2*b.val:ℕ):ℝ))
    (hy : targetReach q m b u ≤ ((m-2*b.val:ℕ):ℝ))
    (h₁ : targetGapReal c s (m-2*b.val) (targetReach p m b t) (targetReach q m b u) γ)
    (h₂ : targetGapReal c s (m-2*b.val) (targetReach q m b u) (targetReach p m b t) γ) :
    targetLowerMass p q c s m b t u ≤ ((1+1/(2*γ)) *
      spinEntry c s (m-2*b.val) ⌊targetReach p m b t⌋₊ ⌊targetReach q m b u⌋₊)^2 := by
  by_cases h : targetReach p m b t < 0 ∨ targetReach q m b u < 0
  · rw [target_reach_empty b c s hp hq h]
    exact sq_nonneg _
  push Not at h
  refine target_lower_corner b hc hs hu ?_ ?_ hγ
    (target_gap_round hc hs hu h.1 h.2 hx hγ h₁)
    (target_gap_round hc hs hu h.2 h.1 hy hγ h₂) ?_ ?_
  · exact_mod_cast (Nat.floor_le h.1).trans hx
  · exact_mod_cast (Nat.floor_le h.2).trans hy
  · exact fun i _ hi => Nat.le_floor ((target_reach_iff b hp i).mp hi)
  · exact fun j _ hj => Nat.le_floor ((target_reach_iff b hq j).mp hj)

end QuantumCommon
