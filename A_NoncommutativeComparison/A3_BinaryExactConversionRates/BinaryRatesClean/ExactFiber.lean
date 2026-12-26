import TiltSpace

noncomputable section
namespace CircleLimits

variable {L : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ} {r : ℝ}

theorem exact_fiber (a : Adjusts p h w) (z : (w, r) ∈ closure (upperSetOf p h))
    {ε : ℝ} (e : 0 < ε) : ∃ i, p i = w ∧ h i < r + ε := by
  obtain ⟨U, op, mem, adj⟩ := a (ε / 2) (half_pos e)
  have near : (w, r) ∈ U ×ˢ Set.Iio (r + ε / 2) :=
    ⟨mem, lt_add_of_pos_right _ (half_pos e)⟩
  obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, i, hi, le⟩ :=
    mem_closure_iff.mp z _ (op.prod isOpen_Iio) near
  change p i = v at hi
  change h i ≤ t at le
  change t < r + ε / 2 at ht
  obtain ⟨j, eq, hj⟩ := adj i (hi.symm ▸ hv)
  exact ⟨j, eq, by linarith⟩

theorem adjusts_of_dist [Fintype L] {C : ℝ}
    (f : ∀ i, ∃ j, p j = w ∧ h j ≤ h i + C * dist (p i) w) : Adjusts p h w := by
  intro ε e
  let U := {v : L → ℝ | C * dist v w < ε}
  have op : IsOpen U := isOpen_lt
    (continuous_const.mul (continuous_id.dist continuous_const)) continuous_const
  refine ⟨U, op, by simpa [U] using e, ?_⟩
  intro i hi
  obtain ⟨j, eq, le⟩ := f i
  exact ⟨j, eq, le.trans (add_le_add_right (le_of_lt hi) _)⟩

theorem adjusts_of_log_dist [Fintype L] {C : ℝ} {f : I → ℝ}
    (bound : ∀ i, ∃ j, p j = w ∧ |Real.log (f j) - Real.log (f i)| ≤ C * dist (p i) w) :
    Adjusts p (fun i => Real.log (f i)) w := by
  apply adjusts_of_dist (C := C)
  intro i
  obtain ⟨j, eq, le⟩ := bound i
  exact ⟨j, eq, by linarith only [(abs_le.mp le).2]⟩

end CircleLimits
#print axioms CircleLimits.exact_fiber
#print axioms CircleLimits.adjusts_of_dist
#print axioms CircleLimits.adjusts_of_log_dist
