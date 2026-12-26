import SimpleFamily

noncomputable section
namespace PeakForms
open JointGrid CongruentForms Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 550000

variable {L : Type} {S : Finset (Packet L)} {m : Packet L → ℕ} {D : ℝ}

theorem fold_sum (hp : ∀ X ∈ S, 0 < m X) (hd : 0 < D) :
    ∃ Z : Packet L, Fintype.card Z.D = (∑ X ∈ S, Fintype.card X.D) ∧
      ∀ {g : Packet L → ℝ}, EvalLaw D g → g Z = ∑ X ∈ S, (m X : ℝ) * g X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Packet.zero L,?_,fun {_} r => ?_⟩
    · rw [Finset.sum_empty]
      exact Fintype.card_eq_zero (α := Empty)
    · let _ : IsEmpty (Packet.zero L).D := inferInstanceAs (IsEmpty Empty)
      rw [r.empty,Finset.sum_empty]
  | @insert X S hx ih =>
    obtain ⟨Z,cz,vz⟩ := ih fun Y hy => hp Y (Finset.mem_insert_of_mem hy)
    let a := (m X : ℝ) ^ D⁻¹
    have p : 0 < (m X : ℝ) := Nat.cast_pos.mpr (hp X (Finset.mem_insert_self _ _))
    have ha : 0 < a := rpow_pos_of_pos p _
    let W := packetOf (fun i => a • X.val i) fun i => (X.hp i).smul ha
    refine ⟨W.sum Z,?_,fun {g} r => ?_⟩
    · change Fintype.card (X.D ⊕ Z.D) = _
      rw [Fintype.card_sum,cz,Finset.sum_insert hx]
    · have e : g W = (m X : ℝ) * g X := by
        refine (r.scale X ha).trans ?_
        rw [show a = (m X : ℝ)^D⁻¹ from rfl,← rpow_mul p.le,inv_mul_cancel₀ hd.ne',rpow_one]
      rw [r.add,e,vz r,Finset.sum_insert hx]

theorem fold_family {P : Packet L} (h : SimpleFamily P S m) (hd : 0 < D) :
    ∃ Z : Packet L, Fintype.card Z.D = (∑ X ∈ S, Fintype.card X.D) ∧
      ∀ {g : Packet L → ℝ}, EvalLaw D g → g Z = g P := by
  obtain ⟨Z,cz,vz⟩ := fold_sum h.pos hd
  exact ⟨Z,cz,fun {_} r => (vz r).trans (h.value r).symm⟩

end PeakForms
#print axioms PeakForms.fold_sum
#print axioms PeakForms.fold_family
