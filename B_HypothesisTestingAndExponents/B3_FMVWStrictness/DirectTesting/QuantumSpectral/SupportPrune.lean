import QuantumSpectral.FarThresholdPrune
import QuantumSpectral.LinearPeakUnionCarry
import QuantumSpectral.FamilyCriterion

/-! For a fixed amplitude we may discard all alternatives whose range
does not contain its columns. No limiting argument over the labels is used. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {X : Space m}

theorem restrict_alternatives (ht : StateFamily T) (ft : T.Finite)
    (hs : StateFamily S) (sub : S ⊆ T)
    (keep : ∀ B ∈ T, carried B X → B ∈ S) :
    X ∈ commonHull T r ↔ X ∈ commonHull S r := by
  constructor
  · intro h
    have cs := (ft.subset sub).isCompact
    have ce := compact_grams (augmented_compact hs cs r)
      (fun D hd => augmented_pos hs r ⟨D,hd⟩)
    obtain ⟨p,hp,nz,hz⟩ := finite_cut (X := X) (show (T \ S).Finite from ft.subset sdiff_subset) carried
      (fun B hb => poly_cut (fun w => hb.2 (keep B hb.1 w)))
    apply hull_cut ce h hp nz
    rintro Y ⟨D,hd,g⟩
    rcases hd with a|⟨B,hb,rfl⟩
    · exact Or.inl ⟨D,Or.inl a,g⟩
    by_cases b : B ∈ S
    · exact Or.inl ⟨_,Or.inr ⟨B,b,rfl⟩,g⟩
    · exact Or.inr (hz B ⟨hb,b⟩ Y (carried_gram (r := r) (ht.2 B hb).1 g))
  · intro h p hp b hb
    apply h p hp b
    rintro Y ⟨D,hd,g⟩
    apply hb Y
    refine ⟨D,?_,g⟩
    rcases hd with a|⟨Z,hz,rfl⟩
    · exact Or.inl a
    exact Or.inr ⟨Z,sub hz,rfl⟩

theorem disjoint_single (ht : StateFamily T) (ft : T.Finite)
    (dis : ∀ B ∈ T, ∀ D ∈ T, B ≠ D → ∀ Y, carried B Y → carried D Y → Y = 0)
    (r : ℝ) (h : X ∈ commonHull T r) : ∃ B ∈ T, X ∈ commonHull {B} r := by
  by_cases z : X = 0
  · obtain ⟨B,hb⟩ := ht.1
    subst X
    refine ⟨B,hb,?_⟩
    intro p hp b k
    exact k _ ⟨B,Or.inl (ht.2 B hb),by simpa using (ht.2 B hb).1.nonneg⟩
  have ex : ∃ B ∈ T, ∀ D ∈ T, carried D X → D = B := by
    by_cases t : ∃ B ∈ T, carried B X
    · obtain ⟨B,hb,y⟩ := t
      exact ⟨B,hb,fun D hd x => Classical.byContradiction fun ne => z (dis D hd B hb ne X x y)⟩
    obtain ⟨B,hb⟩ := ht.1
    exact ⟨B,hb,fun D hd x => False.elim (t ⟨D,hd,x⟩)⟩
  obtain ⟨B,hb,y⟩ := ex
  exact ⟨B,hb,(restrict_alternatives ht ft (ht.single hb) (singleton_subset_iff.mpr hb)
    (fun D hd x => y D hd x)).mp h⟩

theorem finite_pure_witness (ht : StateFamily T) (ft : T.Finite)
    (pure : ∀ B ∈ T, B * B = B) (hs : StateFamily S) (cs : IsCompact S) (r : ℝ) :
    ∃ B ∈ T, strongRate S {B} r = strongRate S T r := by
  obtain ⟨Z,hz,e⟩ := hardest_single hs ht cs r
  obtain ⟨Y,hy⟩ := gram_root ((hs.2 Z hz).1.smul (Real.exp_pos (strongRate {Z} T r)).le)
  have h : Y ∈ commonHull T r := (Positive.gram_rate (hs.2 _ hz)
    (positive_family_of_states ht ft.isCompact) r _ hy).mpr le_rfl
  obtain ⟨B,hb,k⟩ := disjoint_single ht ft (fun D hd U hu ne _ =>
    carried_disjoint (ht.2 D hd) (ht.2 U hu) (pure D hd) (pure U hu) ne) r h
  have b : B ∈ bareRegion T := ⟨(ht.2 B hb).1,fun _ _ _ => ⟨⟨B,hb⟩,le_rfl⟩⟩
  refine ⟨B,hb,le_antisymm (family_label_le hs ht cs ft.isCompact b r) ?_⟩
  rw [e]
  exact ((Positive.gram_rate (hs.2 _ hz) (pos_of_bare b) r _ hy).mp k).trans
    (point_rate_le hs (pos_of_bare b) hz r)

end QuantumSpectral
