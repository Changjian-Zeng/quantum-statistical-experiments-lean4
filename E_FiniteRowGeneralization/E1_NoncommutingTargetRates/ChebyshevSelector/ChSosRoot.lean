import Mathlib

namespace ChebyshevSelector
open Polynomial Filter Topology
variable {a b : ℝ} {u v z : Polynomial ℝ}

theorem closed_nonneg (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, 0 ≤ z.eval t) : ∀ t ∈ Set.Icc a b, 0 ≤ z.eval t := by
  have hsub : Set.Ioo a b ⊆ {t | 0 ≤ z.eval t} := fun t ht => h t ht
  have he := closure_minimal hsub (isClosed_le continuous_const z.continuous)
  rw [closure_Ioo hab.ne] at he
  exact fun _ ht => he ht

theorem left_sign {r : ℝ} (ha : a < r)
    (h : ∀ t ∈ Set.Icc a r, 0 ≤ ((X - C r) * z).eval t) :
    ∀ t ∈ Set.Icc a r, z.eval t ≤ 0 := by
  have hg : ∀ t ∈ Set.Icc a r, 0 ≤ (-z).eval t := by
    apply closed_nonneg ha
    intro t ht
    have he := h t ⟨ht.1.le,ht.2.le⟩
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    rw [eval_neg,neg_nonneg]
    exact nonpos_of_mul_nonneg_right he (sub_neg.mpr ht.2)
  simpa only [eval_neg,neg_nonneg] using hg

theorem right_sign {r : ℝ} (hb : r < b)
    (h : ∀ t ∈ Set.Icc r b, 0 ≤ ((X - C r) * z).eval t) :
    ∀ t ∈ Set.Icc r b, 0 ≤ z.eval t := by
  apply closed_nonneg hb
  intro t ht
  have he := h t ⟨ht.1.le,ht.2.le⟩
  rw [eval_mul,eval_sub,eval_X,eval_C] at he
  exact nonneg_of_mul_nonneg_right he (sub_pos.mpr ht.1)

def IntervalFactor (a b : ℝ) (u : ℝ[X]) : Prop :=
  u = X - C a ∨ u = C b - X ∨ ∃ r : ℝ, u = (X - C r)^2

theorem degree_right (b : ℝ) : (C b - X).natDegree = 1 := by
  rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]

theorem IntervalFactor.degree_pos (hu : IntervalFactor a b u) : 0 < u.natDegree := by
  rcases hu with rfl | rfl | ⟨r,rfl⟩
  · rw [natDegree_X_sub_C]; decide
  · rw [degree_right]; decide
  · rw [natDegree_pow,natDegree_X_sub_C]; decide

theorem factor_at_min (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, 0 ≤ z.eval t) {r : ℝ}
    (hr : r ∈ Set.Icc a b) (he : z.eval r = 0) :
    ∃ u v : ℝ[X], IntervalFactor a b u ∧ z = u*v ∧ ∀ t ∈ Set.Icc a b, 0 ≤ v.eval t := by
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr he)
  subst z
  rcases hr.1.eq_or_lt with ha | ha
  · subst r
    exact ⟨X - C a,w,.inl rfl,rfl,right_sign hab h⟩
  rcases hr.2.eq_or_lt with hb | hb
  · subst r
    refine ⟨C b - X,-w,.inr (.inl rfl),by ring,?_⟩
    intro t ht
    rw [eval_neg,neg_nonneg]
    exact left_sign hab h t ht
  have hl := left_sign (z := w) ha (fun t ht => h t ⟨ht.1,ht.2.trans hb.le⟩)
  have hg := right_sign (z := w) hb (fun t ht => h t ⟨ha.le.trans ht.1,ht.2⟩)
  have hw : w.eval r = 0 := le_antisymm (hl r ⟨ha.le,le_rfl⟩) (hg r ⟨le_rfl,hb.le⟩)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hw)
  subst w
  refine ⟨(X - C r)^2,q,.inr (.inr ⟨r,rfl⟩),by ring,?_⟩
  have hl' : ∀ t ∈ Set.Icc a r, 0 ≤ q.eval t := by
    apply closed_nonneg ha
    intro t ht
    have he := hl t ⟨ht.1.le,ht.2.le⟩
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    exact nonneg_of_mul_nonpos_right he (sub_neg.mpr ht.2)
  have hg' := right_sign hb hg
  intro t ht
  rcases le_total t r with htr | hrt
  · exact hl' t ⟨ht.1,htr⟩
  · exact hg' t ⟨hrt,ht.2⟩

end ChebyshevSelector
