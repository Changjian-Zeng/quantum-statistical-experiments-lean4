import PowerMajorization.Core

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def hinge (r z : ℝ) : ℝ := max (z-r) 0

theorem interpolation (good : (ℝ → ℝ) → Prop)
    (aff : ∀ a b : ℝ, good fun z => a + b * z)
    (step : ∀ g, good g → ∀ r c : ℝ, 0 ≤ c → good fun z => g z + c * hinge r z)
    (f m : ℝ → ℝ) (hs : ∀ x y, f x + m x * (y-x) ≤ f y)
    (S : Finset ℝ) : ∃ g, good g ∧ (∀ x ∈ S, g x = f x) ∧
      ∀ x ∈ S, (∀ y ∈ S, y ≤ x) → ∀ z, x ≤ z → g z = f x + m x * (z-x) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨_,aff 0 0,by simp,by simp⟩
  | insert y S lt ih =>
    suffices ∃ g, good g ∧ (∀ x ∈ S, g x = f x) ∧
        ∀ z, y ≤ z → g z = f y + m y * (z-y) by
      obtain ⟨g,hg,old,top⟩ := this
      refine ⟨g,hg,?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|h
        · simpa using top x le_rfl
        · exact old x h
      · intro x hx hi
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact top
        · exact False.elim ((lt x h).not_ge (hi y (Finset.mem_insert_self _ _)))
    rcases S.eq_empty_or_nonempty with rfl|hS
    · exact ⟨_,aff (f y - m y * y) (m y),by simp,fun z _ => by ring⟩
    obtain ⟨g,hg,eg,tail⟩ := ih
    let x := S.max' hS
    have hx : x ∈ S := S.max'_mem hS
    have hx' : ∀ z ∈ S, z ≤ x := fun z hz => S.le_max' z hz
    have hxy := lt x hx
    let t := (f y - f x)/(y-x)
    have tl : m x ≤ t := (le_div_iff₀ (sub_pos.mpr hxy)).mpr (by linarith [hs x y])
    have tr : t ≤ m y := (div_le_iff₀ (sub_pos.mpr hxy)).mpr (by nlinarith [hs y x])
    refine ⟨_,step _ (step g hg x (t-m x) (sub_nonneg.mpr tl)) y (m y-t) (sub_nonneg.mpr tr),?_,?_⟩
    · intro z hz
      rw [hinge,hinge,max_eq_right (sub_nonpos.mpr (hx' z hz)),
        max_eq_right (sub_nonpos.mpr (lt z hz).le),eg z hz,mul_zero,mul_zero,add_zero,add_zero]
    · intro z hz
      have hz' := hxy.le.trans hz
      rw [hinge,hinge,max_eq_left (sub_nonneg.mpr hz'),max_eq_left (sub_nonneg.mpr hz),
        tail x hx hx' z hz']
      have eq : t * (y-x) = f y - f x := div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
      nlinarith

end PowerMajorization
