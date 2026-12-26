import NegativeOrder
import ChannelBound
import ScalarFamily

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]

theorem negative_bound (Φ : CPTPMap D O) {s : ℝ} (lo : -1 < s) (hi : s < 0)
    {X : Sq D} {Y : Sq O} (hx : X.PosDef) (hy : Y.PosDef) :
    ∃ t : ℝ, Full Φ X Y s t := by
  obtain ⟨r,hr⟩ := negative_identity hi hx Matrix.PosDef.one
  obtain ⟨q,hq⟩ := channel_bound Φ lo (hi.trans zero_lt_one) hi.ne
  obtain ⟨u,hu⟩ := negative_identity hi Matrix.PosDef.one hy
  have h := (hr.trans hq).trans hu
  refine ⟨r + q + u, ?_⟩
  intro I _ _
  apply (h I).congr
  intro T
  rw [amp_comp, amp_id, amp_comp, amp_id]

theorem partial_bound_shift {L : Type} {w : L → ℝ} (hw : OpenPowers w) {P : L → Prop}
    (neg : ∀ i, ¬ P i → w i < 0) {X Y : Packet L} {Φ : CPTPMap X.D Y.D}
    (h : ∀ i, P i → Full Φ (X.val i) (Y.val i) (w i) 0) :
    ∃ x : L → ℝ, (∀ i, P i → x i = 0) ∧ Across w X.val (shiftBy w x Y).val := by
  have b (i : L) : ∃ t : ℝ, (P i → t = 0) ∧ Full Φ (X.val i) (Y.val i) (w i) t := by
    by_cases e : P i
    · exact ⟨0, fun _ => rfl, h i e⟩
    · obtain ⟨t,ht⟩ := negative_bound Φ (hw i).1 (neg i e) (X.hp i) (Y.hp i)
      exact ⟨t, fun p => (e p).elim, ht⟩
  choose x a c using b
  exact ⟨x, a, Φ, fun i => (full_scale (hw i).2.1).mpr (c i)⟩

end SingleSign

#print axioms SingleSign.negative_bound
#print axioms SingleSign.partial_bound_shift
