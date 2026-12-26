import QuantumSpectral.SchattenValues
import QuantumSpectral.TensorMomentEndLimit
import QuantumSpectral.GroupsBound

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {S T : Set (Space d)} {G : Space d} {r a b : ℝ}

/-- Only a lower estimate on scores approaching the endpoint is needed. -/
theorem terminal_below (pg : G.PosSemidef) (g : G ≤ 1) (pm : M ∈ flatStates d)
    (u : b ∈ upperBounds (openValues G M r)) (v : a ∈ closedValues G M r) : a ≤ b := by
  rcases v with hv|⟨s,rfl⟩
  · exact u hv
  let f (t : ℝ) := terminalScore G M r - (1-t)*(r+Real.log d)
  have sub : Ioo (0:ℝ) 1 ⊆ {t | f t ≤ b} :=
    fun t ht => (moment_end_bound pg g pm s r ht).trans (u (show interiorScore G M r t ∈
      openValues G M r from Or.inr ⟨s,t,ht,rfl⟩))
  have cs := closure_minimal sub (isClosed_le (show Continuous f by unfold f; fun_prop) continuous_const)
  rw [closure_Ioo zero_ne_one] at cs
  have p : f 1 ≤ b := cs ⟨zero_le_one,le_rfl⟩
  simpa [f] using p

theorem open_rate (pg : G.PosSemidef) (g : G ≤ 1) (pm : M ∈ flatStates d) (r : ℝ) :
    IsLUB (openValues G M r) (strongRate {M} {G} r) := by
  have top := closed_rate pg pm r
  exact ⟨fun _ e => top.2 (Or.inl e),fun _ u => terminal_below pg g pm u top.1⟩

theorem family_supremum (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (r : ℝ) :
    IsLUB (familyValues openValues S T r) (sSup (oneRates S T r)) := by
  have top := family_maximum hs ht cs ct r
  obtain ⟨G,hg,M,hm,k⟩ := top.1
  constructor
  · rintro _ ⟨B,hb,D,hd,l⟩
    exact top.2 ⟨B,hb,D,hd,Or.inl l⟩
  · intro b u
    exact terminal_below hg.1 (bare_le_one ht hg) (hs.2 M hm)
      (fun _ v => u ⟨G,hg,M,hm,v⟩) k

theorem family_value_eq (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (r : ℝ) :
    sSup (familyValues openValues S T r) = sSup (oneRates S T r) := by
  obtain ⟨G,hg⟩ := ht.1
  obtain ⟨M,hm⟩ := hs.1
  exact (family_supremum hs ht cs ct r).csSup_eq
    ⟨0,G,bare_member ht hg,M,hm,Or.inl rfl⟩

theorem family_tight (hs : StateFamily S) (ht : StateFamily T) (cs : IsCompact S)
    (ct : IsCompact T) (r : ℝ) :
    sSup (familyValues openValues S T r) ≤ sInf (strictCosts S T r) ∧
    (sSup (familyValues openValues S T r) = sInf (strictCosts S T r) ↔
      ∃ M ∈ S, strongRate S T r = strongRate {M} T r ∧ oneWitness {M} T r) := by
  rw [family_value_eq hs ht cs ct,(strict_infimum hs ht r).2.2.1,← family_witness hs ht cs ct]
  exact (best_witness hs ht cs ct r).2

theorem universal_tight (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    (∀ S : Set (Space d), StateFamily S → IsCompact S →
      sSup (familyValues openValues S T r) = sInf (strictCosts S T r)) ↔
      hull (schattenUnion T r) = schattenUnion T r := by
  rw [← schatten_union_eq,← joint_single_equality ht ct]
  exact forall_congr' fun S => forall_congr' fun hs => forall_congr' fun cs =>
    by rw [family_value_eq hs ht cs ct,(strict_infimum hs ht r).2.2.1]

end QuantumSpectral
