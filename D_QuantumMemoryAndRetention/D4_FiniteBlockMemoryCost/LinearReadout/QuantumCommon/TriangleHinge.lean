import QuantumCommon.Core

/-! Removing the largest slope from an upper envelope on the positive quadrant. -/
namespace QuantumCommon

variable {I : Type} [DecidableEq I] {a b : I → ℝ} {S : Finset I}

private theorem triangle_dominates {a b c d x y u x₀ y₀ : ℝ} (ha : c ≤ a)
    (hy₀ : 0 < y₀) (h₀ : x₀ ≤ u * y₀) (h : c*x₀ + d*y₀ ≤ a*x₀ + b*y₀)
    (hy : 0 ≤ y) (hx : u*y ≤ x) : c*x + d*y ≤ a*x + b*y := by
  have h₁ : x₀ * y ≤ x * y₀ := calc
    _ ≤ (u * y₀) * y := mul_le_mul_of_nonneg_right h₀ hy
    _ = u * y * y₀ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx hy₀.le
  apply le_of_mul_le_mul_right _ hy₀
  linarith only [mul_le_mul_of_nonneg_right h hy,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h₁)]

theorem triangle_hinge (a b : I → ℝ) (hS : S.Nonempty) {i j : I} (hi : i ∈ S)
    (hT : (S.erase i).Nonempty) (hj : j ∈ S.erase i)
    (hai : ∀ k ∈ S, a k ≤ a i) (haj : ∀ k ∈ S.erase i, a k ≤ a j)
    (hi' : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ a j*x + b j*y < a i*x + b i*y)
    (hj' : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      ∀ k ∈ S, k ≠ j → a k*x + b k*y < a j*x + b j*y) :
    ∃ c u : ℝ, 0 ≤ c ∧ 0 ≤ u ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      S.sup' hS (fun k => a k*x + b k*y) =
        (S.erase i).sup' hT (fun k => a k*x + b k*y) + c * (x - min x (u*y)) := by
  obtain ⟨x₀,y₀,hx₀,hy₀,hwin⟩ := hj'
  obtain ⟨x₁,y₁,hx₁,hy₁,hiw⟩ := hi'
  obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
  have hjw := hwin i hi hne.symm
  have hax := mul_le_mul_of_nonneg_right (hai j hjs) hx₀
  have hy : 0 < y₀ := by
    by_contra! h
    rw [le_antisymm h hy₀] at hjw
    linarith
  have hb : b i < b j := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hy₀]
  have ha : a j < a i := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hx₁, mul_le_mul_of_nonneg_right hb.le hy₁]
  let u := (b j - b i)/(a i - a j)
  have h₀ : 0 < a i - a j := sub_pos.mpr ha
  have he : (a i - a j) * u = b j - b i := by unfold u; field_simp
  have ht : x₀ ≤ u*y₀ := by
    apply le_of_mul_le_mul_left _ h₀
    rw [← mul_assoc, he]
    linarith
  refine ⟨a i - a j,u,h₀.le,div_nonneg (sub_nonneg.mpr hb.le) h₀.le,?_⟩
  intro x y _ hy'
  let f := fun k => a k*x + b k*y
  have he' : f i = f j + (a i - a j) * (x-u*y) := by
    rw [mul_sub, ← mul_assoc (a i - a j) u, he]
    unfold f
    ring
  have hsub : (S.erase i).sup' hT f ≤ S.sup' hS f :=
    Finset.sup'_le _ _ fun k hk => Finset.le_sup' f (Finset.mem_of_mem_erase hk)
  rcases le_total x (u*y) with h|h
  · rw [min_eq_left h, sub_self, mul_zero, add_zero]
    refine le_antisymm (Finset.sup'_le _ _ ?_) hsub
    intro k hk
    by_cases hki : k = i
    · subst k
      have hle : f i ≤ f j := by
        rw [he']
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h₀.le (sub_nonpos.mpr h))
      exact hle.trans (Finset.le_sup' f hj)
    · exact Finset.le_sup' f (Finset.mem_erase.mpr ⟨hki,hk⟩)
  · have hl : (S.erase i).sup' hT f = f j := by
      refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' f hj)
      intro k hk
      by_cases hkj : k = j
      · exact hkj ▸ le_rfl
      exact triangle_dominates (haj k hk) hy ht
        (hwin k (Finset.mem_of_mem_erase hk) hkj).le hy' h
    have hi' : S.sup' hS f = f i := by
      refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' f hi)
      intro k hk
      by_cases hki : k = i
      · exact hki ▸ le_rfl
      have hj' : f j ≤ f i := by
        rw [he']
        exact le_add_of_nonneg_right (mul_nonneg h₀.le (sub_nonneg.mpr h))
      have hle := Finset.le_sup' f (Finset.mem_erase.mpr ⟨hki,hk⟩)
      exact hle.trans (hl.le.trans hj')
    rw [min_eq_right h]
    change S.sup' hS f = (S.erase i).sup' hT f + _
    rw [hi', hl]
    exact he'

end QuantumCommon
