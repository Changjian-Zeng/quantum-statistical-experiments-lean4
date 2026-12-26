import SingleDirect
import TableSlope
import ArcValues

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed SlopeForms CircleRead PeakForms
open JointGrid SingleSign CongruentForms TargetForms
set_option maxHeartbeats 340000

def lowerRatio {L : Type} [Fintype L] [DecidableEq L] (x : ℝ) (s : L → ℝ)
    (X Y : Packet L) : Prop :=
  ((∀ l, 0 < s l) ∧ (∀ l, s l ≤ 1) ∧ ∃ j k : PhaseLabel (Option L),
    0 < tableOrder s j k ∧
    traceRatio x (directPair j k) (tableOrder s j k) (plusInput X) (plusInput Y)) ∨
  (∃ b : L, s b < 0 ∧ -1 < s b ∧ (∀ l, l ≠ b → 0 < s l) ∧
    (∀ l, l ≠ b → s l ≤ 1) ∧ ∃ i : PhaseLabel L,
    traceRatio x (singleMatrix b i) (singleOrder b s (freq i)) X Y)

theorem single_table_trace {L : Type} [Fintype L] (b : L) (i : PhaseLabel L)
    (q : ℝ) (X : Packet L) :
    traceValue (directRead i) q (minusInput b X) = traceValue (singleMatrix b i) q X := by
  unfold traceValue
  rw [direct_eq, single_direct]
  rfl

theorem lower_of_row {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    {x : ℝ} {s : L → ℝ} {X Y : Packet L} (t : OpenPowers s) (e : rowRatio x s X Y) :
    lowerRatio x s X Y := by
  rcases e with ⟨p, j, k, _, _, m, z⟩ | ⟨b, w, p, i, _, _, z⟩
  · have q : 0 < tableOrder s j k :=
      inv_pos.mpr (Finset.sum_pos (fun l _ => mul_pos (p l) (m l)) Finset.univ_nonempty)
    exact Or.inl ⟨p, fun l => (t l).2.1.le, j, k, q, z⟩
  · refine Or.inr ⟨b, w, (t b).1, p, fun l _ => (t l).2.1.le, i, ?_⟩
    unfold traceRatio at z
    rw [single_table_trace, single_table_trace] at z
    exact z

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

def lowerValues (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) : Set ℝ :=
  {x | Nonempty u.F ∧ ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L)
    (a : L → Fin 2) (s : L → ℝ), lowerRatio x s (sample u hz a s) (sample v hy a s)}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B)

theorem lower_bound [Nonempty v.F] {R : ℝ} (g : R ∈ blockSlopes (plainBlocks Z B)) :
    R ∈ lowerBounds (lowerValues u v hz hy) := by
  rintro x ⟨nu, L, fl, dl, a, s, e⟩
  rcases e with ⟨p, h, j, k, q, z⟩ | ⟨b, t, d, p, h, i, z⟩
  · exact trace_ratio_lower (pair_actual hz hy u v g a s j k p h q) z
  · exact trace_ratio_lower (single_actual hz hy u v g a s b i t d p h) z

theorem lower_subset : directValues u v hz hy ⊆ lowerValues u v hz hy := by
  rintro x ⟨nu, L, fl, dl, nl, a, s, t, e⟩
  exact ⟨nu, L, fl, dl, a, s, lower_of_row t.1 e⟩

end ArcOrder
#print axioms ArcOrder.lowerRatio
#print axioms ArcOrder.single_table_trace
#print axioms ArcOrder.lower_of_row
#print axioms ArcOrder.lowerValues
#print axioms ArcOrder.lower_bound
#print axioms ArcOrder.lower_subset
