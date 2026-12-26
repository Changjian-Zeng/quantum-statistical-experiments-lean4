import QuantumCommon.TargetBarrier
import QuantumCommon.TargetEnvelope

/-! Reducing a rectangular angular mass to the single entry at its upper corner. -/
namespace QuantumCommon
open Real

variable {c s γ : ℝ} {h k l : ℕ} {S T : Finset ℕ}

private theorem lower_gap {j : ℕ} (hγ : 0 < γ) (hg : targetGap c s h k l γ)
    (hj : j ≤ l) : targetGap c s h k j γ :=
  ⟨hg.1, hg.2.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr hj) _) (by positivity))⟩

private theorem ratio_bound (hγ : 0 < γ) :
    (1+γ)^2/((1+γ)^2-1) ≤ 1+1/(2*γ) := by
  have hd : 0 < (1+γ)^2-1 := by nlinarith
  have he : (1+γ)^2/((1+γ)^2-1) = 1 + 1/((1+γ)^2-1) := by
    rw [div_eq_iff hd.ne', add_mul, one_mul, div_mul_cancel₀ _ hd.ne', sub_add_cancel]
  rw [he]
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by nlinarith))

theorem target_corner_mass (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hk : k ≤ h) (hl : l ≤ h) (hγ : 0 < γ)
    (h₁ : targetGap c s h k l γ) (h₂ : targetGap c s h l k γ)
    (hS : ∀ i ∈ S, i ≤ k) (hT : ∀ j ∈ T, j ≤ l) :
    targetMass c s h S T ≤ ((1+1/(2*γ)) * spinEntry c s h k l)^2 := by
  let K := 1+1/(2*γ)
  have hK : 0 < K := by unfold K; positivity
  have hleft (j : ℕ) (hj : j ∈ T) :
      ∑ i ∈ S, spinEntry c s h i j ^ 2 ≤ K * spinEntry c s h j k ^ 2 := by
    have hj' := hT j hj
    have ht := target_gap_column hc hs hu (hj'.trans hl) hk hγ (lower_gap hγ h₁ hj')
    rw [spin_entry_symm c s (hj'.trans hl) hk]
    have hsub : S ⊆ Finset.range (k+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hS i hi))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (ht.trans (mul_le_mul_of_nonneg_right (ratio_bound hγ) (sq_nonneg _)))
  have hright : ∑ j ∈ T, spinEntry c s h j k ^ 2 ≤ K * spinEntry c s h k l ^ 2 := by
    have ht := target_gap_column hc hs hu hk hl hγ h₂
    rw [spin_entry_symm c s hk hl]
    have hsub : T ⊆ Finset.range (l+1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hT j hj))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (ht.trans (mul_le_mul_of_nonneg_right (ratio_bound hγ) (sq_nonneg _)))
  refine (target_mass_le c s h S T).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hleft).trans ?_
  rw [← Finset.mul_sum, mul_pow, sq K, mul_assoc]
  exact mul_le_mul_of_nonneg_left hright hK.le

theorem target_lower_corner {p q t u : ℝ} {m : ℕ} (b : Fin (m/2+1))
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hk : k ≤ m-2*b.val) (hl : l ≤ m-2*b.val) (hγ : 0 < γ)
    (h₁ : targetGap c s (m-2*b.val) k l γ) (h₂ : targetGap c s (m-2*b.val) l k γ)
    (hS : ∀ i ≤ m-2*b.val, spinEnergy p m b.val + spinSlope p * i ≤ t → i ≤ k)
    (hT : ∀ j ≤ m-2*b.val, spinEnergy q m b.val + spinSlope q * j ≤ u → j ≤ l) :
    targetLowerMass p q c s m b t u ≤ ((1+1/(2*γ)) * spinEntry c s (m-2*b.val) k l)^2 := by
  refine target_corner_mass hc hs hu hk hl hγ h₁ h₂ ?_ ?_
  · exact fun i hi => (target_slots_mem p _ b i).mp hi |>.elim (hS i)
  · exact fun j hj => (target_slots_mem q _ b j).mp hj |>.elim (hT j)

end QuantumCommon
