import RayBase
import RayTraceBound

noncomputable section
namespace RayForms
open JointGrid CongruentForms Real QCert Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

variable {L D : Type} [Fintype D] [DecidableEq D]

def repeatSlot (X : Packet L) (i : L) : Packet L :=
  packetOf (fun _ : L => X.val i) (fun _ => X.hp i)

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem slot_compare (h : Ordinary c g) {A B : L → Sq D}
    (ha : ∀ j, (A j).PosDef) (hb : ∀ j, (B j).PosDef)
    (le : ∀ j, c j ≠ 0 → A j ≤ B j) : g (packetOf A ha) ≤ g (packetOf B hb) := by
  classical
  let x (j : L) := if c j = 0 then log (((B j)⁻¹ * A j).trace.re + 1) else 0
  have e : (∑ j, x j * c j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases z : c j = 0 <;> simp [x,z]
  have bound (j : L) : A j ≤ exp (x j) • B j := by
    by_cases z : c j = 0
    · obtain ⟨pos,up⟩ := trace_dominate (ha j).posSemidef (hb j)
      rw [show x j = log (((B j)⁻¹ * A j).trace.re + 1) by simp [x,z],
        exp_log (add_pos_of_nonneg_of_pos pos one_pos)]
      exact up.trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (hb j).posSemidef.nonneg)
    simpa only [x,ite_eq_right z,exp_zero,one_smul] using le j z
  simpa only [e,exp_zero,one_mul] using ordinary_bound h x ha hb bound

theorem repeat_value (h : Ordinary c g) (X : Packet L) (i : L)
    (hz : ∀ j, j ≠ i → c j = 0) : g X = g (repeatSlot X i) := by
  have eq (j : L) (hj : c j ≠ 0) : j = i := by
    by_contra ne
    exact hj (hz j ne)
  exact le_antisymm
    (slot_compare h X.hp (fun _ => X.hp i) (fun j hj => by rw [eq j hj]))
    (slot_compare h (fun _ => X.hp i) X.hp (fun j hj => by rw [eq j hj]))

end RayForms
#print axioms RayForms.repeatSlot
#print axioms RayForms.slot_compare
#print axioms RayForms.repeat_value
