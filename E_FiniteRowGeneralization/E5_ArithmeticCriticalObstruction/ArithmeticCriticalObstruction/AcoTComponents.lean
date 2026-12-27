import AcoTSlice

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem rejection_sides {u v : ℝ} (h : (u,v) ∈ RatRegion) {s : Set ℝ}
    (hs : s ∈ 𝓝 v) :
    (∃ b : ℚ, (b:ℝ) ∈ s ∧ (b:ℝ) < v ∧ (u,(b:ℝ)) ∈ Omega ∧ ¬ Accept (u,(b:ℝ))) ∧
    (∃ b : ℚ, (b:ℝ) ∈ s ∧ v < (b:ℝ) ∧ (u,(b:ℝ)) ∈ Omega ∧ ¬ Accept (u,(b:ℝ))) := by
  obtain ⟨ho,⟨a,ha⟩,_⟩ := h
  change (a:ℝ) = u at ha
  subst u
  have he : Continuous (fun t : ℝ => ((a:ℝ),t)) := continuous_const.prodMk continuous_id
  have hm : ∀ᶠ y in 𝓝 v, y ∈ s ∧ ((a:ℝ),y) ∈ Omega :=
    Filter.Eventually.and hs (he.continuousAt.eventually_mem (omega_open.mem_nhds ho))
  obtain ⟨l,r,⟨hl,hr⟩,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  obtain ⟨y,hy,hy'⟩ := exists_between hr
  obtain ⟨b,hb,hb',hn⟩ := rejected_fiber a isOpen_Ioo
    (show x ∈ Ioo l v from ⟨hx,hx'⟩) (hw ⟨hx,hx'.trans hr⟩).2
  obtain ⟨c,hc,hc',hn'⟩ := rejected_fiber a isOpen_Ioo
    (show y ∈ Ioo v r from ⟨hy,hy'⟩) (hw ⟨hl.trans hy,hy'⟩).2
  exact ⟨⟨b,(hw ⟨hb.1,hb.2.trans hr⟩).1,hb.2,hb',hn⟩,
    ⟨c,(hw ⟨hl.trans hc.1,hc.2⟩).1,hc.1,hc',hn'⟩⟩

theorem slice_component_single {u : ℝ} {A : Set ℝ} (ha : SliceCorrect u A)
    (x : A) (hx : (u,x.val) ∈ RatRegion) :
    connectedComponent x = {x} := by
  let B := (Subtype.val : A → ℝ) '' connectedComponent x
  have hb : B.OrdConnected :=
    (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn).ordConnected
  have hu : B ⊆ A := by rintro _ ⟨a,_,rfl⟩; exact a.property
  have h : x.val ∈ B := ⟨x,mem_connectedComponent,rfl⟩
  apply Set.Subset.antisymm
  · intro y hy
    have hy' : y.val ∈ B := ⟨y,hy,rfl⟩
    rcases lt_trichotomy y.val x.val with h₁|h₁|h₁
    · obtain ⟨b,hb',hb'',ho,hn⟩ := (rejection_sides hx (Ioi_mem_nhds h₁)).1
      exact (hn ((ha b ho).mp (hu (hb.out hy' h ⟨le_of_lt hb',hb''.le⟩)))).elim
    · exact Set.mem_singleton_iff.mpr (Subtype.ext h₁)
    obtain ⟨b,hb',hb'',ho,hn⟩ := (rejection_sides hx (Iio_mem_nhds h₁)).2
    exact (hn ((ha b ho).mp (hu (hb.out h hy' ⟨hb''.le,le_of_lt hb'⟩)))).elim
  exact Set.singleton_subset_iff.mpr mem_connectedComponent

theorem slice_marks_mem {q : ℕ} (hq : 3 ≤ q) {A : Set ℝ}
    (ha : SliceCorrect (sliceBase q) A) {v : ℝ} (hv : v ∈ sliceMarks q) : v ∈ A := by
  obtain ⟨⟨ho,_,⟨b,hb⟩⟩,hy⟩ := slice_mark hq hv
  change (b:ℝ) = v at hb
  subst v
  exact (ha b ho).mpr hy

theorem slice_components {q : ℕ} (hq : 3 ≤ q) {A : Set ℝ}
    (ha : SliceCorrect (sliceBase q) A) :
    Nonempty (Fin (sliceCount q) ↪ ConnectedComponents A) := by
  let f (x : ↥(sliceMarks q)) : A := ⟨x.val,slice_marks_mem hq ha x.property⟩
  have hi : Function.Injective (fun x => ConnectedComponents.mk (f x)) := by
    intro x y h
    have he := ConnectedComponents.coe_eq_coe.mp h
    rw [slice_component_single ha (f x) (slice_mark hq x.property).1,
      slice_component_single ha (f y) (slice_mark hq y.property).1] at he
    exact Subtype.ext (congrArg (Subtype.val : A → ℝ) (Set.singleton_eq_singleton_iff.mp he))
  let e := Fintype.equivFinOfCardEq (α := ↥(sliceMarks q))
    ((Fintype.card_coe _).trans (slice_marks_card hq))
  exact ⟨e.symm.toEmbedding.trans ⟨_,hi⟩⟩

end ArithmeticCriticalObstruction

