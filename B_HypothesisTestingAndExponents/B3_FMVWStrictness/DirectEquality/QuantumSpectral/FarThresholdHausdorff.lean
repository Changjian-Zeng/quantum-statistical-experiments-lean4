import QuantumSpectral.DistanceProfile

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T : Set (Space m)} {r : ℝ}

def directedLength (S T : Set (Space m)) : ℝ :=
  sSup ((fun X => distTo X T) '' S)

def hausdorffLength (S T : Set (Space m)) : ℝ :=
  max (directedLength S T) (directedLength T S)

def absoluteDifferences (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  (fun X => |strongRate {X} S r - strongRate {X} T r|) '' flatStates m

theorem directed_length_lub (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T) :
    IsLUB ((fun X => distTo X T) '' S) (directedLength S T) := by
  refine isLUB_csSup (hs.1.image _) ?_
  refine ⟨2,?_⟩
  rintro _ ⟨X,hx,rfl⟩
  change distTo X T ≤ 2
  nlinarith [(profile_bound (A := X) (hs.2 X hx) ht ct).2, sq_nonneg (topOverlap X T)]

theorem directed_length_gap (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (hr : 0 ≤ r) :
    cappedLog r (1 - directedLength S T ^ 2 / 4) ≤ sSup (rateDifferences S T r) := by
  have g := readback_gap hs ht cs ct hr
  have ne : (rateDifferences S T r).Nonempty :=
    (hs.1.mono (show S ⊆ flatStates m from fun X hx => hs.2 X hx)).image _
  rw [g.2.1.csSup_eq ne]
  have cc : Continuous (fun d : ℝ => cappedLog r (1 - d^2 / 4)) := by
    apply Continuous.neg
    apply Continuous.log
    · fun_prop
    · exact fun _ => (lt_max_of_lt_left (Real.exp_pos _)).ne'
  have sub : (fun X => distTo X T) '' S ⊆
      {d : ℝ | cappedLog r (1 - d^2 / 4) ≤ sSup (sourceDifferences S T r)} := by
    rintro _ ⟨X,hx,rfl⟩
    have b := (distance_profile (A := X) (hs.2 X hx) ht ct r).2
    exact b.1.trans (b.2.trans (g.1.1 ⟨X,hx,rfl⟩))
  exact closure_minimal sub (isClosed_le cc continuous_const)
    ((directed_length_lub hs ht ct).mem_closure (hs.1.image _))

theorem absolute_gap_max (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (hr : 0 ≤ r) :
    sSup (absoluteDifferences S T r) =
      max (sSup (rateDifferences S T r)) (sSup (rateDifferences T S r)) := by
  have ne : (flatStates m).Nonempty := hs.1.mono (fun X hx => hs.2 X hx)
  have h := (readback_gap hs ht cs ct hr).2.1
  have k := (readback_gap ht hs ct cs hr).2.1
  rw [h.csSup_eq (ne.image _),k.csSup_eq (ne.image _)]
  have lub : IsLUB (absoluteDifferences S T r)
      (max (sSup (sourceDifferences S T r)) (sSup (sourceDifferences T S r))) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      dsimp only
      rw [abs_eq_max_neg,neg_sub]
      exact max_le_max (h.1 ⟨X,hx,rfl⟩) (k.1 ⟨X,hx,rfl⟩)
    · intro a ha
      apply max_le
      · apply h.2
        rintro _ ⟨X,hx,rfl⟩
        exact (le_abs_self _).trans (ha ⟨X,hx,rfl⟩)
      · apply k.2
        rintro _ ⟨X,hx,rfl⟩
        dsimp only
        rw [← neg_sub]
        exact (neg_le_abs _).trans (ha ⟨X,hx,rfl⟩)
  exact lub.csSup_eq (ne.image _)

theorem hausdorff_length_gap (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (hr : 0 ≤ r) :
    cappedLog r (1 - hausdorffLength S T ^ 2 / 4) ≤ sSup (absoluteDifferences S T r) := by
  rw [absolute_gap_max hs ht cs ct hr,hausdorffLength]
  rcases le_total (directedLength S T) (directedLength T S) with h|h
  · rw [max_eq_right h]
    exact le_max_of_le_right (directed_length_gap ht hs ct cs hr)
  · rw [max_eq_left h]
    exact le_max_of_le_left (directed_length_gap hs ht cs ct hr)

end QuantumSpectral

#print axioms QuantumSpectral.directedLength
#print axioms QuantumSpectral.hausdorffLength
#print axioms QuantumSpectral.absoluteDifferences
#print axioms QuantumSpectral.directed_length_lub
#print axioms QuantumSpectral.directed_length_gap
#print axioms QuantumSpectral.absolute_gap_max
#print axioms QuantumSpectral.hausdorff_length_gap
