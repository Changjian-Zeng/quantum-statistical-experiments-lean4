import QuantumCommon.CenterFlags

namespace QuantumCommon
open CatalystCenterPetz
variable {h a b d e : ℕ} {X : Experiment h a} {K : Experiment h d} {L : Experiment h e}

/-- Inclusion of the two reachability relations where target supports, respectively
target states, must agree. Order runs opposite to the power of the catalyst. -/
def FinerFor (X : Experiment h a) (E : MinimalCatalystCentralDecomp L)
    (D : MinimalCatalystCentralDecomp K) : Prop :=
  (∀ i j, Relation.EqvGen (Coactive E) i j → Relation.EqvGen (Coactive D) i j) ∧
  (∀ i j, Relation.EqvGen (LinkedEqual X E) i j → Relation.EqvGen (LinkedEqual X D) i j)

theorem component_forward {Y : Experiment h b} (hb : 0 < b) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K) (hl : IsValidExperiment L)
    {D : MinimalCatalystCentralDecomp K} {E : MinimalCatalystCentralDecomp L}
    (hh : FinerFor X E D) (hp : 0 < catalyticAsymptoticRate X Y K) :
    0 < catalyticAsymptoticRate X Y L := by
  obtain ⟨hs,ht⟩ := (shared_two_components hb hx he hy hk D).mp hp
  exact (shared_two_components hb hx he hy hl E).mpr
    ⟨fun i j p => hs _ _ (hh.2 i j p),fun i j p => ht _ _ (hh.1 i j p)⟩

theorem flag_class {R : Fin h → Fin h → Prop} {i j : Fin h}
    (e : Relation.EqvGen R i j) (k : Fin h) :
    Relation.EqvGen R k i ↔ Relation.EqvGen R k j :=
  ⟨fun p => .trans _ _ _ p e,fun p => .trans _ _ _ p (.symm _ _ e)⟩

/-- Two-dimensional flags suffice to detect inclusion on arbitrary targets.
No injectivity of X is required. -/
theorem component_test (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hk : IsValidExperiment K) (hl : IsValidExperiment L)
    (D : MinimalCatalystCentralDecomp K) (E : MinimalCatalystCentralDecomp L) :
    (∀ Y : Experiment h 2, IsValidExperiment Y →
      0 < catalyticAsymptoticRate X Y K → 0 < catalyticAsymptoticRate X Y L) ↔
      FinerFor X E D := by
  classical
  refine ⟨fun tr => ?_,fun f _ hy => component_forward (by decide) hx he hy hk hl f⟩
  constructor
  · intro i j hij
    by_contra hbad
    let Y : Experiment h 2 := fun t => thinFlag (decide (Relation.EqvGen (Coactive D) i t))
    have hy : IsValidExperiment Y := (center_valid_iff Y).mpr (fun _ => thin_flag_valid _)
    have hy' : ∀ p q, Relation.EqvGen (Coactive D) p q → Y p = Y q := by
      intro p q pq
      simp only [Y,flag_class pq i]
    have hr := tr Y hy ((shared_fixed_positive (by decide) hx he hy hk D).mpr
      ⟨fun p q e _ => hy' _ _ (.rel _ _ e),fun p q e => by rw [hy' p q e]⟩)
    have ht := ((shared_two_components (by decide) hx he hy hl E).mp hr).2 i j hij
    have hself : Relation.EqvGen (Coactive D) i i := .refl _
    exact thin_flag_ne (by simpa [Y,hself,hbad] using ht)
  · intro i j hij
    by_contra hbad
    let Y : Experiment h 2 := fun t => fullFlag (decide (Relation.EqvGen (LinkedEqual X D) i t))
    have hy : IsValidExperiment Y := (center_valid_iff Y).mpr (fun _ => full_flag_valid _)
    have hp : 0 < catalyticAsymptoticRate X Y K := by
      apply (shared_two_components (by decide) hx he hy hk D).mpr
      constructor
      · intro p q pq
        simp only [Y,flag_class pq i]
      · intro p q _
        simp only [Y,full_flag_top]
    have ht := ((shared_two_components (by decide) hx he hy hl E).mp (tr Y hy hp)).1 i j hij
    have hself : Relation.EqvGen (LinkedEqual X D) i i := .refl _
    exact full_flag_ne (by simpa [Y,hself,hbad] using ht)

theorem fixed_source_comparison (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (hk : IsValidExperiment K) (hl : IsValidExperiment L)
    (D : MinimalCatalystCentralDecomp K) (E : MinimalCatalystCentralDecomp L) :
    (∀ {b : ℕ}, 0 < b → ∀ Y : Experiment h b, IsValidExperiment Y →
      0 < catalyticAsymptoticRate X Y K → 0 < catalyticAsymptoticRate X Y L) ↔
      FinerFor X E D :=
  ⟨fun h => (component_test hx he hk hl D E).mp (h (by decide : 0 < 2)),
    fun f _ hb _ hy => component_forward hb hx he hy hk hl f⟩

end QuantumCommon
