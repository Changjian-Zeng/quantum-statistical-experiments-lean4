import PinOrdLog

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {L : Type} {P : L → Prop} {w : L → ℝ} {f : Packet L → ℝ}

theorem extend_step (hw : ClosedPowers w) {P : L → Prop}
    {X Y : Packet L} {Φ : CPTPMap X.D Y.D}
    (h : ∀ i, P i → Step Φ (X.val i) (Y.val i) (w i)) :
    ∃ x : L → ℝ, (∀ i, P i → x i = 0) ∧ Through w X (shiftBy w x Y) := by
  have b (i : L) : ∃ t : ℝ, (P i → t = 0) ∧
      Step Φ (X.val i) (exp (-w i * t / 2) • Y.val i) (w i) := by
    by_cases e : P i
    · exact ⟨0, fun _ => rfl, by simpa using h i e⟩
    obtain ⟨lo,hi,ne⟩ := hw i
    rcases hi.eq_or_lt with q|q
    · let A := Φ.apply (associated (X.val i))
      let B := associated (Y.val i)
      have hp := associated_pos (Y.hp i)
      have d := RayForms.trace_dominate
        (Φ.apply_posSemidef (associated_pos (X.hp i)).posSemidef) hp
      let u := (B⁻¹ * A).trace.re
      have du : 0 < u + 1 := add_pos_of_nonneg_of_pos d.1 one_pos
      refine ⟨log (u + 1),fun z => (e z).elim,fun _ => ?_,fun z => (q.not_lt z).elim⟩
      rw [q,associated_scale (Y.hp i),exp_log du]
      exact d.2.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        hp.posSemidef.nonneg)
    have k : ∃ t : ℝ, Full Φ (X.val i) (Y.val i) (w i) t := by
      rcases lt_or_gt_of_ne ne with a|a
      · exact negative_bound Φ lo a (X.hp i) (Y.hp i)
      · exact positive_bound Φ a q (X.hp i) (Y.hp i)
    obtain ⟨t,ht⟩ := k
    exact ⟨t,fun z => (e z).elim,fun z => (q.ne z).elim,fun _ => (full_scale q).mpr ht⟩
  choose x a c using b
  exact ⟨x, a, Φ, c⟩

variable [Fintype L] [DecidableEq L]

theorem trim_step_le (hw : ClosedPowers w) (r : ClosedReading w f)
    (off : ∀ i, ¬ P i → coeff w f i = 0) {X Y : Packet L}
    (h : Through (selected w P) (trim P X) (trim P Y)) :
    f X ≤ f Y := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨x,hx,ac⟩ := extend_step hw (P := P) (X := X) (Y := Y) (Φ := Φ)
    (fun i hi => hΦ ⟨i,hi⟩)
  exact (r.mono ac).trans_eq (axis_inactive r off hx Y)

theorem trim_step_eq (hw : ClosedPowers w) (r : ClosedReading w f)
    (off : ∀ i, ¬ P i → coeff w f i = 0) {X Y : Packet L}
    (h : trim P X = trim P Y) : f X = f Y := by
  apply le_antisymm
  · apply trim_step_le hw r off
    rw [h]
    exact through_self _ _
  · apply trim_step_le hw r off
    rw [h]
    exact through_self _ _

theorem descend_closed (hw : ClosedPowers w) (r : ClosedReading w f)
    (off : ∀ i, ¬ P i → coeff w f i = 0) :
    ∃ g : Packet {i // P i} → ℝ, ClosedReading (fun i : {i // P i} => w i.val) g ∧
      ∀ X, f X = g (trim P X) := by
  let g := fun Y : Packet {i // P i} => f (pad P Y)
  have e (X : Packet L) : f X = g (trim P X) :=
    trim_step_eq hw r off (trim_pad P (trim P X)).symm
  refine ⟨g,⟨fun X h => r.pos (pad P X) h,?_,?_,?_,?_⟩,e⟩
  · intro X Y
    have h := r.add (pad P X) (pad P Y)
    rw [e,trim_sum,trim_pad,trim_pad] at h
    exact h
  · intro X Y
    have h := r.mul (pad P X) (pad P Y)
    rw [e,trim_prod,trim_pad,trim_pad] at h
    exact h
  · intro t
    change g (trim P (lineTest w (fun _ => t))) = _
    rw [← e,r.scalar]
  · intro X Y h
    apply trim_step_le hw r off (X := pad P X) (Y := pad P Y)
    rw [trim_pad,trim_pad]
    exact h

theorem active_axes (hw : ClosedPowers w) (r : ClosedReading w f) :
    ∃ P : L → Prop, (∃ i, P i) ∧
      ∃ g, ClosedReading (selected w P) g ∧ (∀ X, f X = g (trim P X)) ∧
        ∀ i, 0 < coeff (selected w P) g i := by
  let P := fun i => 0 < coeff w f i
  have off (i : L) (h : ¬ P i) : coeff w f i = 0 :=
    le_antisymm (le_of_not_gt h) (axis_nonneg r i)
  obtain ⟨g,rg,e⟩ := descend_closed hw r off
  refine ⟨P,?_,g,rg,e,?_⟩
  · by_contra! h
    have v := Finset.sum_eq_zero (s:=Finset.univ) fun i _ => off i (h i)
    exact one_ne_zero ((axis_sum r).symm.trans v)
  · intro i
    rw [coeff_trim e]
    exact i.property

end PinOrd
#print axioms PinOrd.extend_step
#print axioms PinOrd.trim_step_le
#print axioms PinOrd.trim_step_eq
#print axioms PinOrd.descend_closed
#print axioms PinOrd.active_axes
