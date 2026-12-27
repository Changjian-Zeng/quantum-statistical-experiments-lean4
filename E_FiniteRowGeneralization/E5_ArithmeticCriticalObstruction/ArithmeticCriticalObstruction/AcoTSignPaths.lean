import AcoTPolynomial
import AcoTPaths

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def signLocus {J : Type} (P : J → Polynomial ℝ) (f : (J → SignType) → Prop) : Set ℝ :=
  {x | f (fun j => SignType.sign ((P j).eval x))}

theorem sign_interval_alternative {J : Type} [Fintype J]
    (P : J → Polynomial ℝ) (f : (J → SignType) → Prop) (a b : ℝ) :
    (Icc a b ∩ signLocus P f).Finite ∨
      (interior (Icc a b ∩ signLocus P f)).Nonempty := by
  classical
  let S := Finset.univ.biUnion (fun j => (P j).roots.toFinset)
  by_cases h : (Icc a b ∩ signLocus P f) ⊆ ({a,b} ∪ (S : Set ℝ))
  · exact Or.inl (((finite_singleton b).insert a |>.union S.finite_toSet).subset h)
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
  have ha : a < x := lt_of_le_of_ne hx.1.1 (by
    intro e; apply hn; left; exact Or.inl e.symm)
  have hb : x < b := lt_of_le_of_ne hx.1.2 (by
    intro e; apply hn; left; exact Or.inr e)
  have hr (j : J) : x ∉ (P j).roots := by
    intro h'
    exact hn (Or.inr (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr h'⟩))
  have hs : ∀ᶠ y in 𝓝 x, ∀ j, SignType.sign ((P j).eval y) =
      SignType.sign ((P j).eval x) := Filter.eventually_all.mpr (fun j => sign_stable _ (hr j))
  right
  refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [Ioo_mem_nhds ha hb,hs] with y hy he
  refine ⟨Ioo_subset_Icc_self hy,?_⟩
  have h' : (fun j => SignType.sign ((P j).eval y)) =
      (fun j => SignType.sign ((P j).eval x)) := funext he
  change f _
  rw [h']
  exact hx.2

theorem no_countable_sign_paths {ι : Type} [Countable ι] {J : ι → Type}
    [∀ i, Fintype (J i)] (P : ∀ i, J i → Polynomial ℝ)
    (f : ∀ i, (J i → SignType) → Prop) :
    ¬ ∀ t ∈ Icc (1/3:ℝ) (2/3),
      (∃ i, f i (fun j => SignType.sign ((P i j).eval (curveZ t)))) ↔ Irrational t :=
  curve_no_paths (fun i => signLocus (P i) (f i))
    (fun i => sign_interval_alternative (P i) (f i) _ _)

theorem curve_no_sign_cover {ι : Type} [Countable ι] {J : ι → Type}
    [∀ i, Fintype (J i)] (P : ∀ i, J i → Polynomial ℝ)
    (f : ∀ i, (J i → SignType) → Prop) :
    (CurveBand ∩ ⋃ i, signLocus (P i) (f i)) ≠ CurveNo := by
  intro h
  apply no_countable_sign_paths P f
  intro t ht
  have he : curveZ t ∈ CurveBand := by
    rw [← curve_interval]
    exact ⟨t,ht,rfl⟩
  rw [← curve_negative_iff ht,← h,Set.mem_inter_iff,Set.mem_iUnion]
  exact ⟨fun h' => ⟨he,h'⟩,And.right⟩

end ArithmeticCriticalObstruction

