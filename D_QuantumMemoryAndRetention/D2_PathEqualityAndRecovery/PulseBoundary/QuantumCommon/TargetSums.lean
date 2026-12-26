import QuantumCommon.TargetMass

/-! Finite rectangle sums and separable bounds for angular mass. -/
namespace QuantumCommon
open Matrix

variable {c s C L : ℝ} {h : ℕ} {S T S' T' : Finset ℕ}

private theorem mask_sum (f : ℕ → ℝ) (hi : ∀ i ∈ S, i ≤ h) :
    (∑ i : Fin (h+1), if i.val ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ S then f i else 0), ← Finset.sum_filter]
  have he : (Finset.range (h+1)).filter (fun i => i ∈ S) = S := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun hs =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi i hs)), hs⟩⟩
  rw [he]

theorem target_mass_eq (c s : ℝ) (hi : ∀ i ∈ S, i ≤ h) (hj : ∀ j ∈ T, j ≤ h) :
    targetMass c s h S T = ∑ i ∈ S, ∑ j ∈ T, spinEntry c s h i j ^ 2 := by
  rw [targetMass, ← mask_sum (fun i => ∑ j ∈ T, spinEntry c s h i j ^ 2) hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i.val ∈ S
  · simp only [hs, true_and, ite_true]
    exact mask_sum (fun j => spinEntry c s h i.val j ^ 2) hj
  · simp [hs]

theorem target_mass_mono (c s : ℝ) (h : ℕ) (hs : S ⊆ S') (ht : T ⊆ T') :
    targetMass c s h S T ≤ targetMass c s h S' T' := by
  unfold targetMass
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i hij
    rw [ite_eq_left (And.intro (hs hij.1) (ht hij.2))]
  · split
    · exact sq_nonneg _
    · exact le_rfl

theorem target_mass_le (c s : ℝ) (h : ℕ) (S T : Finset ℕ) :
    targetMass c s h S T ≤ ∑ i ∈ S, ∑ j ∈ T, spinEntry c s h i j ^ 2 := by
  let A (R : Finset ℕ) := R.filter (fun i => i ≤ h)
  have he : targetMass c s h S T = targetMass c s h (A S) (A T) := by
    unfold targetMass
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [A, Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt]
  have hx (R : Finset ℕ) : ∀ i ∈ A R, i ≤ h := fun _ hi => (Finset.mem_filter.mp hi).2
  rw [he, target_mass_eq c s (hx S) (hx T)]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T)
      (fun j _ _ => sq_nonneg (spinEntry c s h i j))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem target_mass_separable (u v : ℕ → ℝ)
    (hu : ∑ i ∈ S, u i ^ 2 ≤ L) (hv : ∑ j ∈ T, v j ^ 2 ≤ L)
    (ha : ∀ i ∈ S, ∀ j ∈ T, |spinEntry c s h i j| ≤ C * u i * v j) :
    targetMass c s h S T ≤ (C * L)^2 := by
  have h₀ := (Finset.sum_nonneg (s := S) fun i _ => sq_nonneg (u i)).trans hu
  refine (target_mass_le c s h S T).trans ?_
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, (C * u i * v j)^2 := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (ha i hi j hj) 2)
    _ = C^2 * (∑ i ∈ S, u i ^ 2) * ∑ j ∈ T, v j ^ 2 := by
      simp only [mul_pow, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ C^2 * L * L := mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg C)) hv
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) h₀)
    _ = _ := by ring

end QuantumCommon
