import PureGrid

noncomputable section
namespace CircleLimits

variable {L : Type} [Fintype L]

theorem split_coordinates (f : ((L → ℝ) × ℝ) →L[ℝ] ℝ) :
    ∃ y : L → ℝ, ∀ z : (L → ℝ) × ℝ, f z = z.2 * f (0, 1) + ∑ i, z.1 i * y i := by
  classical
  let e (i : L) : (L → ℝ) × ℝ := (Pi.single i 1, 0)
  refine ⟨fun i => f (e i), fun z => ?_⟩
  have d : z.2 • ((0, 1) : (L → ℝ) × ℝ) + ∑ i, z.1 i • e i = z := by
    apply Prod.ext
    · funext j
      simp [e, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    · simp [e, Prod.snd_sum]
  exact (congrArg f d).symm.trans (by simp only [map_add, map_sum, map_smul, smul_eq_mul])

theorem split_point {S : Set ((L → ℝ) × ℝ)} {w : L → ℝ} {r t : ℝ}
    (c : Convex ℝ S) (s : IsClosed S) (h : (w, r) ∉ S) (p : (w, t) ∈ S) (l : r < t) :
    ∃ (y : L → ℝ) (k : ℝ), r + (∑ i, w i * y i) < k ∧
      ∀ z ∈ S, k ≤ z.2 + (∑ i, z.1 i * y i) := by
  obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_point_closed c s h
  obtain ⟨b, coord⟩ := split_coordinates f
  have a : 0 < f (0, 1) := by
    have lt := below.trans (above _ p)
    rw [coord, coord (w, t)] at lt
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr l.le)
    rw [sub_mul]
    exact sub_pos.mpr (lt_of_add_lt_add_right lt)
  let y := fun i => b i / f (0, 1)
  have eq (z : (L → ℝ) × ℝ) : f z / f (0, 1) = z.2 + ∑ i, z.1 i * y i := by
    rw [coord z, add_div, mul_div_cancel_right₀ _ a.ne', Finset.sum_div]
    simp only [y, mul_div_assoc]
  refine ⟨y, u / f (0, 1), ?_, fun z hz => ?_⟩
  · exact (eq (w, r)).symm.trans_lt (div_lt_div_of_pos_right below a)
  · exact (div_le_div_of_nonneg_right (above z hz).le a.le).trans_eq (eq z)

end CircleLimits

#print axioms CircleLimits.split_coordinates
#print axioms CircleLimits.split_point
