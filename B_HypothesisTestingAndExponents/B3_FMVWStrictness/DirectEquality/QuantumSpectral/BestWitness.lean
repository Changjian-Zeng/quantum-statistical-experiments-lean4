import QuantumSpectral.SingleCandidate
import QuantumSpectral.FarThresholdCompactUnion
import QuantumSpectral.SupportPrune

/-! Compare the best single physical rate with the common rate. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

theorem best_witness (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (r : ℝ) :
    IsGreatest (oneRates S T r) (sSup (oneRates S T r)) ∧
    sSup (oneRates S T r) ≤ strongRate S T r ∧
    (sSup (oneRates S T r) = strongRate S T r ↔ oneWitness S T r) := by
  have g := rates_top_of_compact hs ht cs ct (singleUnion_compact ht ct r)
  obtain ⟨B,hb,eq⟩ := g.1
  have h := eq.ge.trans (family_label_le hs ht cs ct hb r)
  refine ⟨g,h,fun e => ⟨B,hb,eq.trans e⟩,?_⟩
  rintro ⟨D,hd,k⟩
  exact le_antisymm h (k.ge.trans (g.2 ⟨D,hd,rfl⟩))

theorem joint_single_equality (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    (∀ S : Set (Space m), StateFamily S → IsCompact S →
      sSup (oneRates S T r) = strongRate S T r) ↔
      hull (singleUnion T r) = singleUnion T r := by
  rw [← universal_witness ht ct r]
  exact ⟨fun h U hu cu => (best_witness hu ht cu ct r).2.2.mp (h U hu cu),
    fun h U hu cu => (best_witness hu ht cu ct r).2.2.mpr (h U hu cu)⟩

theorem pure_quantifiers (ht : StateFamily T) (ft : T.Finite)
    (pure : ∀ B ∈ T, B * B = B) (many : T.Nontrivial) (hr : 0 < r) :
    (∀ S : Set (Space m), StateFamily S → IsCompact S →
      ∃ B ∈ T, strongRate S {B} r = strongRate S T r) ∧
    ¬ ∃ G ∈ bareRegion T, ∀ A ∈ flatStates m, strongRate {A} {G} r = strongRate {A} T r := by
  refine ⟨fun _ hs cs => finite_pure_witness ht ft pure hs cs r,?_⟩
  rw [universal_candidate ht ft.isCompact hr]
  rintro ⟨G,rfl⟩
  exact many.not_subsingleton subsingleton_singleton

end QuantumSpectral
