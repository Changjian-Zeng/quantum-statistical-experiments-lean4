import QuantumCommon.AdaptiveLevels
import QuantumCommon.AdaptiveCount

/-! Accumulating the threshold counts along an arbitrary choice of columns. -/
noncomputable section
namespace QuantumCommon
variable {d : ℕ}

theorem adaptive_layer (m : Fin d → Fin d → ℝ) (C : ℝ)
    (p q : Fin d → ℝ) (r : Fin d → Fin d)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hd : Antitone p) (he : Antitone q) (h : ∀ i, ¬ rowSparse m C i (r i)) :
    ∑ i, min (p i) (q (r i)) ≤ C * ∑ i, ∑ j, min (p i) (q j) * m i j := by
  let s := Finset.univ.image (fun z : Fin d × Fin d => min (p z.1) (q z.2))
  have hs : ∀ t ∈ s, 0 ≤ t := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    exact le_min (hp _) (hq _)
  obtain ⟨w,hw,hl⟩ := adaptive_levels s hs
  have hmin (i j : Fin d) :
      (∑ t ∈ s, if t ≤ min (p i) (q j) then w t else 0) = min (p i) (q j) :=
    hl _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  calc
    _ = ∑ t ∈ s, w t * ∑ i, if t ≤ min (p i) (q (r i)) then (1 : ℝ) else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm (s := s)]
      exact Finset.sum_congr rfl fun i _ => (hmin i (r i)).symm
    _ ≤ ∑ t ∈ s, w t * (C * ∑ i, ∑ j, if t ≤ min (p i) (q j) then m i j else 0) :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (adaptive_count m C p q r hm hc hd he h t) (hw t ht)
    _ = C * ∑ i, ∑ j, min (p i) (q j) * m i j := by
      have hs1 (t z : ℝ) : w t * (C * z) = C * (w t * z) := mul_left_comm _ _ _
      simp_rw [hs1]
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Eq.trans ?_ (congrArg (fun a => a * m i j) (hmin i j))
      simp only [Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]

end QuantumCommon

