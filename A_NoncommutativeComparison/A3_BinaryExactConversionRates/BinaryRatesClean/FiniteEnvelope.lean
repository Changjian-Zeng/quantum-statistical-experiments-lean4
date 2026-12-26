import ShearData

noncomputable section

namespace SphereCalculus

open Matrix SphereMoments Set Metric

theorem finite_envelope {I : Type*} {g : (Unit → ℂ) → ℝ} {f : I → (Unit → ℂ) → ℝ}
    (b : Continuous g) (c : ∀ i, Continuous (f i)) (ε : ℝ) (_e : 0 < ε)
    (a : ∀ w, star w ⬝ᵥ w = 1 → ∃ i, f i w < g w + ε) :
    ∃ s : Finset I, s.Nonempty ∧
      ∀ w, star w ⬝ᵥ w = 1 → ∃ i ∈ s, f i w < g w + ε := by
  let _ : CompactSpace (Shell Unit) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let U (i : I) := {w | f i w - g w < ε}
  have op (i) : IsOpen (U i) := isOpen_lt ((c i).sub b) continuous_const
  have cover : range (shellVec (D := Unit)) ⊆ ⋃ i, U i := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨i, hi⟩ := a _ (shell_one v)
    exact mem_iUnion.mpr ⟨i, sub_lt_iff_lt_add'.mpr hi⟩
  obtain ⟨s, hs⟩ := (isCompact_range shell_continuous).elim_finite_subcover U op cover
  have hit (w : Unit → ℂ) (hw : star w ⬝ᵥ w = 1) : ∃ i ∈ s, f i w < g w + ε := by
    have mem : WithLp.toLp 2 w ∈ sphere (0 : Space Unit) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, ← ray_norm, WithLp.ofLp_toLp, hw,
        Complex.one_re, Real.sqrt_one]
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hs (show w ∈ range shellVec from ⟨⟨_, mem⟩, rfl⟩))
    exact ⟨i, hi, sub_lt_iff_lt_add'.mp h⟩
  obtain ⟨i, hi, _⟩ := hit (fun _ => 1) (by simp [dotProduct])
  exact ⟨s, ⟨i, hi⟩, hit⟩

end SphereCalculus

#print axioms SphereCalculus.finite_envelope
