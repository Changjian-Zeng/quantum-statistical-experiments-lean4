import QuantumCommon.EdgeRegionPair

/-! Every triple in the scalar bounds for the two common roots and
their joint root is attained by two pairs of commuting qutrits.
Zero masses are included without any approximation. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker

theorem cross_tensor_root {x y a b : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    commonRoot (crossLeft x ⊗ₖ crossLeft a) (crossRight y ⊗ₖ crossRight b) =
      min (x*a) (y*b) := by
  have hL := (crossLeft_state hx).1
  have hR := (crossRight_state hy).1
  have hA := (crossLeft_state ha).1
  have hB := (crossRight_state hb).1
  have h := profile_min (hL.kronecker hA) (hR.kronecker hB)
  have e : commonProfile (crossLeft x ⊗ₖ crossLeft a) (crossRight y ⊗ₖ crossRight b) ''
      Set.Icc (0:ℝ) 1 = edgeSeg (x*a) (y*b) '' Set.Icc (0:ℝ) 1 := by
    apply Set.image_congr
    intro s hs
    rw [profile_tensor hL hR hA hB hs, cross_profile hx hy hs, cross_profile ha hb hs]
    exact edge_seg_mul hx.1 hy.1 ha.1 hb.1 s
  rw [e] at h
  exact h.unique (edge_seg_min (mul_nonneg hx.1 ha.1) (mul_nonneg hy.1 hb.1))

theorem edge_region {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hl : x*y ≤ z) (hu : z ≤ min x y) :
    ∃ A B C D : Sq (Fin 3), IsQuantumState A ∧ IsQuantumState B ∧
      IsQuantumState C ∧ IsQuantumState D ∧ commonRoot A B = x ∧ commonRoot C D = y ∧
      commonRoot (A ⊗ₖ C) (B ⊗ₖ D) = z := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  obtain ⟨c,hc,he⟩ : ∃ c : ℝ, c ∈ Set.Icc y 1 ∧ x*c = z := by
    rcases hx.1.eq_or_lt with h | h
    · refine ⟨1,⟨hy.2,le_rfl⟩,?_⟩
      rw [← h,zero_mul] at hl
      rw [mul_one]
      exact le_antisymm (h.symm.le.trans hl) h₁
    · exact ⟨z/x, ⟨(le_div_iff₀ h).mpr (by rwa [mul_comm]),
        (div_le_iff₀ h).mpr (by rwa [one_mul])⟩, mul_div_cancel₀ _ h.ne'⟩
  have hc' : c ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.trans hc.1,hc.2⟩
  have ho : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨crossLeft x, crossRight 1, crossLeft c, crossRight y,
    crossLeft_state hx, crossRight_state ho, crossLeft_state hc', crossRight_state hy,
    (cross_root hx ho).trans (min_eq_left hx.2),
    (cross_root hc' hy).trans (min_eq_right hc.1), ?_⟩
  rw [cross_tensor_root hx ho hc' hy, he, one_mul, min_eq_left h₂]

end QuantumCommon
