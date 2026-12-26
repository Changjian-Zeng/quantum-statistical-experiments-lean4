import QuantumSpectral.MetricGapPure
import QuantumSpectral.FarThresholdCount
import QuantumSpectral.BestWitness

/-! Removal of countably many pure labels at the actual rate. The retained
family is compact and nonempty. No assertion about exact finite lengths. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {U : Set (Space m)}

theorem bare_member (ht : StateFamily T) (ha : A ∈ T) : A ∈ bareRegion T :=
  ⟨(ht.2 A ha).1,fun _ _ _ => ⟨⟨A,ha⟩,le_rfl⟩⟩

theorem peel_rate (ht : StateFamily T) (ct : IsCompact T) (hu : StateFamily U)
    (cu : IsCompact U) (sub : U ⊆ T) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B * B = B)
    (ha : A ∈ flatStates m) (away : A ∉ T \ U) (r : ℝ) :
    strongRate {A} T r = strongRate {A} U r := by
  let e := strongRate {A} T r
  let E := augmentedTests T r
  let F := augmentedTests U r
  have hs : StateFamily ({A} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact ha⟩
  apply le_antisymm _ (rate_mono hs ht hs hu
    (fun n => best_restrict hs ht hs (Subset.refl _) sub n le_rfl))
  have src : Real.exp e • A ∈ bareRegion E := ⟨ha.1.smul (Real.exp_pos _).le,
    (strong_power ha ht ct r e).1.mp le_rfl⟩
  have missing : E \ F ⊆ (fun Z => Real.exp r • Z) '' (T \ U) := by
    rintro Y ⟨h,g⟩
    rcases h with d|⟨B,hb,rfl⟩
    · exact False.elim (g (Or.inl d))
    exact ⟨B,⟨hb,fun w => g (Or.inr ⟨B,w,rfl⟩)⟩,rfl⟩
  have h : Real.exp e • A ∈ bareRegion F := by
    apply omit_countable (augmented_compact ht ct r) (augmented_compact hu cu r)
      (fun Y hy => augmented_pos ht r ⟨Y,hy⟩) (fun Y hy => augmented_pos hu r ⟨Y,hy⟩)
      ⟨A,Or.inl ha⟩ ((co.image _).mono missing) _ src
    intro Y hy
    obtain ⟨B,hb,rfl⟩ := missing hy
    exact pure_cut ha (ht.2 B hb.1) (pure B hb) (fun h => away (h.symm ▸ hb))
      (Real.exp_pos _) (Real.exp_pos _).le
  exact (strong_power ha hu cu r e).1.mpr h.2

theorem member_rate (ht : StateFamily T) (ct : IsCompact T) (ha : A ∈ T) (r : ℝ) :
    strongRate {A} T r = max 0 r := by
  have hx := ht.2 A ha
  have hs := ht.single ha
  apply le_antisymm (rate_upper hs ht r)
  exact max_le (rate_nonneg hs ht r) ((strong_power hx ht ct r r).1.mpr
    (fun _ _ _ => ⟨⟨_,Or.inr ⟨A,ha,rfl⟩⟩,le_rfl⟩))

theorem countable_pure_rate (ht : StateFamily T) (ct : IsCompact T) (co : T.Countable)
    (pure : ∀ B ∈ T, B * B = B) (ha : A ∈ flatStates m) (away : A ∉ T) (r : ℝ) :
    strongRate {A} T r = 0 := by
  obtain ⟨Z,hz⟩ := ht.1
  have ne : A ≠ Z := by rintro rfl; exact away hz
  exact (peel_rate ht ct (ht.single hz) isCompact_singleton (singleton_subset_iff.mpr hz)
    (co.mono sdiff_subset) (fun B hb => pure B hb.1) ha (fun h => away h.1) r).trans
      (pure_singly ha (ht.2 Z hz) (pure Z hz) ne r)

theorem countable_pure_witness (ht : StateFamily T) (ct : IsCompact T) (co : T.Countable)
    (pure : ∀ B ∈ T, B * B = B) (hs : StateFamily S) (cs : IsCompact S) (r : ℝ) :
    ∃ B ∈ T, strongRate S {B} r = strongRate S T r := by
  obtain ⟨Z,hz,e⟩ := hardest_single hs ht cs r
  by_cases z : Z ∈ T
  · have g := bare_member ht z
    refine ⟨Z,z,le_antisymm (family_label_le hs ht cs ct g r) ?_⟩
    rw [e,member_rate ht ct z]
    exact (member_rate (ht.single z) isCompact_singleton (mem_singleton Z) r).ge.trans
      (point_rate_le hs (pos_of_bare g) hz r)
  · obtain ⟨B,hb⟩ := ht.1
    have g := bare_member ht hb
    refine ⟨B,hb,le_antisymm (family_label_le hs ht cs ct g r) ?_⟩
    rw [e,countable_pure_rate ht ct co pure (hs.2 Z hz) z r]
    exact Positive.rate_nonneg hs (pos_of_bare g) r

end QuantumSpectral
