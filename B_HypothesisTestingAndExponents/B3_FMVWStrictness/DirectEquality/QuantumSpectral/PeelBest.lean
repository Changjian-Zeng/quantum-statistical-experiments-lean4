import QuantumSpectral.PeelRate
import QuantumSpectral.LinearPeakUnionPeel

/-! Both comparison values are unchanged away from the deleted labels. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {U : Set (Space m)}

theorem bare_mono {G : Space m} (sub : U ⊆ T) (hg : G ∈ bareRegion U) :
    G ∈ bareRegion T := by
  refine ⟨hg.1,?_⟩
  intro n f hf
  obtain ⟨Z,hz⟩ := hg.2 n f hf
  exact ⟨⟨Z.val,sub Z.property⟩,hz⟩

theorem peel_best (ht : StateFamily T) (ct : IsCompact T) (hu : StateFamily U)
    (cu : IsCompact U) (sub : U ⊆ T) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B * B = B)
    (ha : A ∈ flatStates m) (away : A ∉ T \ U) (r : ℝ) :
    sSup (oneRates {A} T r) = sSup (oneRates {A} U r) := by
  have hs : StateFamily ({A} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact ha⟩
  have t := (best_witness hs ht isCompact_singleton ct r).1
  have u := (best_witness hs hu isCompact_singleton cu r).1
  obtain ⟨G,hg,e⟩ := t.1
  obtain ⟨D,hd,f⟩ := u.1
  apply le_antisymm _ (f.ge.trans (t.2 ⟨D,bare_mono sub hd,rfl⟩))
  apply e.ge.trans
  rcases bareRegion_peel ht ct sub cu hu.1 co pure hg with h|⟨B,hb,k⟩
  · exact u.2 ⟨G,h,rfl⟩
  have z : G ∈ bareRegion {B} :=
    ⟨hg.1,fun _ _ hf => ⟨⟨B,rfl⟩,hf.order hg.1 (ht.2 B hb.1).1 k⟩⟩
  have no : A ≠ B := by rintro rfl; exact away hb
  have lo := one_label_le ha (ht.single hb.1) isCompact_singleton z r
  rw [pure_singly ha (ht.2 B hb.1) (pure B hb) no r] at lo
  exact lo.trans ((Positive.rate_nonneg hs (pos_of_bare hd) r).trans_eq f)

theorem peel_witness (ht : StateFamily T) (ct : IsCompact T) (hu : StateFamily U)
    (cu : IsCompact U) (sub : U ⊆ T) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B * B = B)
    (ha : A ∈ flatStates m) (away : A ∉ T \ U) (r : ℝ) :
    oneWitness {A} T r ↔ oneWitness {A} U r := by
  have hs : StateFamily ({A} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact ha⟩
  rw [← (best_witness hs ht isCompact_singleton ct r).2.2,
      ← (best_witness hs hu isCompact_singleton cu r).2.2,
      peel_best ht ct hu cu sub co pure ha away,
      peel_rate ht ct hu cu sub co pure ha away]

theorem peel_forward (ht : StateFamily T) (ct : IsCompact T) (hu : StateFamily U)
    (cu : IsCompact U) (sub : U ⊆ T) (co : (T \ U).Countable)
    (pure : ∀ B ∈ T \ U, B * B = B)
    (h : hull (singleUnion U r) = singleUnion U r) :
    hull (singleUnion T r) = singleUnion T r := by
  apply (all_witness_iff ht ct r).mp
  intro Z hz
  by_cases z : Z ∈ T \ U
  · exact ⟨Z,bare_member ht z.1, (member_rate (ht.single z.1) isCompact_singleton
      (mem_singleton Z) r).trans (member_rate ht ct z.1 r).symm⟩
  · exact (peel_witness ht ct hu cu sub co pure hz z r).mpr ((all_witness_iff hu cu r).mpr h Z hz)

end QuantumSpectral
