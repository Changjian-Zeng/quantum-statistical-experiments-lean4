import RayBase

namespace RayForms
open CongruentForms Real

theorem limit_entry {I : Type*} (f : I → ℝ) (hn : ∀ i, 0 ≤ f i)
    {t : ℝ} (ht : 0 < t) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → ∃ i, (t * f i)^n ≤ ((n:ℝ)+1)^d) :
    ∃ z : ℝ, z ∈ closure (Set.range f) ∧ t * z ≤ 1 := by
  let S := closure (Set.range f)
  have mem (i : I) : f i ∈ S := subset_closure (Set.mem_range_self i)
  obtain ⟨i,_⟩ := h 1 one_pos
  have ne : S.Nonempty := ⟨_,mem i⟩
  have lo : S ⊆ Set.Ici 0 := closure_minimal (Set.range_subset_iff.mpr hn) isClosed_Ici
  have bb : BddBelow S := ⟨0,lo⟩
  have he : sInf S ∈ S := isClosed_closure.csInf_mem ne bb
  have p := mul_nonneg ht.le (show 0 ≤ sInf S from lo he)
  refine ⟨sInf S,he,growth_limit (D := 1) (k := d) p zero_le_one one_pos ?_⟩
  intro n hn'
  obtain ⟨j,hj⟩ := h n hn'
  rw [rpow_one,rpow_one,one_pow,mul_one]
  exact (pow_le_pow_left₀ p (mul_le_mul_of_nonneg_left (csInf_le bb (mem j)) ht.le) n).trans hj

end RayForms
#print axioms RayForms.limit_entry