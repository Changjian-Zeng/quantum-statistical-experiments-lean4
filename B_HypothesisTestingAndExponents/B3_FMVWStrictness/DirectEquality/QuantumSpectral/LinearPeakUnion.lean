import QuantumSpectral.FarThreshold
import QuantumSpectral.ProfileHull

/-! A union over single positive witnesses and its polynomial hull.
A witness is not required to have trace one. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {T : Set (Space m)} {r : ℝ} {X G : Space m}

def singleUnion (T : Set (Space m)) (r : ℝ) : Set (Space m) :=
  {X | ∃ G ∈ bareRegion T, X ∈ hull (gramSet (augmentedTests {G} r))}

def commonHull (T : Set (Space m)) (r : ℝ) : Set (Space m) :=
  hull (gramSet (augmentedTests T r))

theorem singleUnion_iff_trial (ht : StateFamily T) :
    X ∈ singleUnion T r ↔
      ∃ G ∈ bareRegion T, TrialMax (fun A : ↥(augmentedTests {G} r) => A.val) (X*Xᴴ) := by
  obtain ⟨Y,hy⟩ := ht.1
  have eq (G : Space m) (hg : G ∈ bareRegion T) :
      X ∈ hull (gramSet (augmentedTests {G} r)) ↔
      TrialMax (fun A : ↥(augmentedTests {G} r) => A.val) (X*Xᴴ) := by
    have pg : Positive.PositiveFamily {G} :=
      ⟨by rintro A rfl; exact hg.1,isCompact_singleton⟩
    exact gram_hull ⟨Y,Or.inl (ht.2 Y hy)⟩ (Positive.augmented_compact (ht.2 Y hy) pg r)
      (fun Z hz => Positive.augmented_pos pg r ⟨Z,hz⟩)
  exact ⟨fun ⟨G,hg,h⟩ => ⟨G,hg,(eq G hg).mp h⟩,
    fun ⟨G,hg,h⟩ => ⟨G,hg,(eq G hg).mpr h⟩⟩

theorem commonHull_iff_trial (ht : StateFamily T) (ct : IsCompact T) :
    X ∈ commonHull T r ↔
      TrialMax (fun A : ↥(augmentedTests T r) => A.val) (X*Xᴴ) := by
  obtain ⟨Y,hy⟩ := ht.1
  exact gram_hull ⟨Y,Or.inl (ht.2 Y hy)⟩ (augmented_compact ht ct r)
    (fun Z hz => augmented_pos ht r ⟨Z,hz⟩)

theorem gram_subset_singleUnion (ht : StateFamily T) (r : ℝ) :
    gramSet (augmentedTests T r) ⊆ singleUnion T r := by
  have mem (G) (hg : G ∈ T) : G ∈ bareRegion T :=
    ⟨(ht.2 G hg).1,fun _ _ _ => ⟨⟨G,hg⟩,le_rfl⟩⟩
  rintro X ⟨Y,hY,hx⟩
  rcases hY with h | ⟨G,hg,rfl⟩
  · obtain ⟨G,hg⟩ := ht.1
    exact ⟨G,mem G hg,fun _ _ _ b => b X ⟨Y,Or.inl h,hx⟩⟩
  · exact ⟨G,mem G hg,fun _ _ _ b => b X ⟨_,Or.inr ⟨G,rfl,rfl⟩,hx⟩⟩

theorem zero_mem_singleUnion (ht : StateFamily T) (r : ℝ) : 0 ∈ singleUnion T r := by
  obtain ⟨Y,hy⟩ := ht.1
  exact gram_subset_singleUnion ht r ⟨Y,Or.inl (ht.2 Y hy),by
    simpa using (ht.2 Y hy).1.nonneg⟩

/-- Keep one G for every degree before expanding its domination trial by trial. -/
theorem singleUnion_subset_commonHull (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    singleUnion T r ⊆ commonHull T r := by
  intro X hx
  obtain ⟨G,hg,q⟩ := (singleUnion_iff_trial ht).mp hx
  apply (commonHull_iff_trial ht ct).mpr
  intro n f hf
  obtain ⟨⟨Y,hy⟩,le⟩ := q n f hf
  change f (X*Xᴴ) ≤ f Y at le
  rcases hy with h | ⟨Z,hz,rfl⟩
  · exact ⟨⟨Y,Or.inl h⟩,le⟩
  have ez : Z = G := hz
  subst Z
  obtain ⟨⟨W,hw⟩,top⟩ := hg.2 n f hf
  refine ⟨⟨_,Or.inr ⟨W,hw,rfl⟩⟩,le.trans ?_⟩
  change f (Real.exp r • G) ≤ f (Real.exp r • W)
  rw [hf.exp_scale hg.1,hf.exp_scale (ht.2 W hw).1]
  exact mul_le_mul_of_nonneg_left top (Real.exp_pos _).le

theorem hull_singleUnion (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    hull (singleUnion T r) = commonHull T r := by
  apply Subset.antisymm
  · intro X hx p hp b hb
    exact hx p hp b (fun Z hz => singleUnion_subset_commonHull ht ct r hz p hp b hb)
  · intro X hx p hp b hb
    exact hx p hp b (fun Z hz => hb Z (gram_subset_singleUnion ht r hz))

end QuantumSpectral

#print axioms QuantumSpectral.singleUnion
#print axioms QuantumSpectral.commonHull
#print axioms QuantumSpectral.singleUnion_iff_trial
#print axioms QuantumSpectral.commonHull_iff_trial
#print axioms QuantumSpectral.gram_subset_singleUnion
#print axioms QuantumSpectral.zero_mem_singleUnion
#print axioms QuantumSpectral.singleUnion_subset_commonHull
#print axioms QuantumSpectral.hull_singleUnion
