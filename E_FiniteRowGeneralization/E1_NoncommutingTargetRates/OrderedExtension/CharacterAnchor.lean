import CharacterOrdinary
import OrderFamily
import RayRedundant

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon OrderFamily CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {F : System T → ℝ}


variable [Fintype T] {w : T → ℝ}

theorem dominant_coordinate (unique : ∀ i j, 0 < w i → 0 < w j → i = j)
    (hs : ∑ i, w i = 1) :
    ∃ b : T, 0 < w b ∧ (∀ i, i ≠ b → w i ≤ 0) ∧ (1 < w b ∨ ∀ i, i ≠ b → w i = 0) := by
  obtain ⟨b,hb⟩ : ∃ b, 0 < w b := by
    by_contra! h
    have z := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  have hn (i : T) (ne : i ≠ b) : w i ≤ 0 :=
    le_of_not_gt (fun p => ne (unique i b p hb))
  refine ⟨b,hb,hn,or_iff_not_imp_left.mpr ?_⟩
  intro le
  have e := Finset.add_sum_erase Finset.univ w (Finset.mem_univ b)
  have n (i : T) (hi : i ∈ Finset.univ.erase b) := hn i (Finset.mem_erase.mp hi).1
  have z : ∑ i ∈ Finset.univ.erase b, w i = 0 :=
    le_antisymm (Finset.sum_nonpos n) (by linarith)
  exact fun i hi => (Finset.sum_eq_zero_iff_of_nonpos n).mp z i
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)

theorem upper_collapse {b : T} (r : OrderFamily.Upper w (packetRead F))
    (hb : 0 < w b) (hs : ∑ i, w i = 1) (hz : ∀ i, i ≠ b → w i = 0)
    (X : States T) (hu : F 1 = 1) : packetRead F X.val.val ≤ 1 := by
  let Y := RayForms.repeatSlot X.val.val b
  have o := r.ordinary hb hs (fun i hi => (hz i hi).le)
  have le : packetRead F (mirror b (mirror b X.val.val)) ≤ packetRead F (mirror b (mirror b Y)) := by
    refine RayForms.slot_compare o (mirror_pos b X.val.val.hp) (mirror_pos b Y.hp) ?_
    intro i hi
    by_cases e : i = b
    · subst i
      simp only [mirrorAt,ite_true]
      exact le_rfl
    exact False.elim (hi (by simp [mirrorCoeff,e,hz i e]))
  rw [mirror_twice,mirror_twice] at le
  obtain ⟨Φ,h⟩ := constant_state_channel Unit _ (states_valid X b)
  have e : Exact (Packet.one T).val Y.val := by
    refine ⟨Φ,fun i => ?_⟩
    change Φ.apply 1 = X.val.val.val b
    rw [h]
    simp
  have eq : packetRead F (Packet.one T) = 1 := (packet_mass F (pureUnit T)).trans hu
  exact le.trans ((r.mono _ _ e).trans_eq eq)

variable [Nonempty T]

theorem upper_packet (hp : ∀ A, 0 < F A) (hu : F 1 = 1)
    (ha : ∀ A B, F (A+B) = F A + F B) (hm : ∀ A B, F (A*B) = F A * F B)
    (h : ∀ A B, reaches A B → F A ≤ F B) {X : States T} (strict : 1 < F (mass X)) :
    ∃ (w : T → ℝ) (b : T), 1 < w b ∧ (∑ i, w i) = 1 ∧
      (∀ i, i ≠ b → w i ≤ 0) ∧ OrderFamily.Upper w (packetRead F) := by
  obtain ⟨w,u,s,q⟩ := PositiveCharacters.sub_form (scalar_character hp hu hm)
    (scalar_degree hm (uniform_character hp hu ha)) (scalar_sub ha h)
  have r : OrderFamily.Upper w (packetRead F) := ⟨scalar_packet hp hm q,packet_add ha,packet_backward h⟩
  obtain ⟨b,hb,hn,hb'|hz⟩ := dominant_coordinate u s
  · exact ⟨w,b,hb',s,hn,r⟩
  have le := upper_collapse r hb s hz X hu
  rw [packet_mass] at le
  exact False.elim (strict.not_ge le)

end PacketSystems.Lift
