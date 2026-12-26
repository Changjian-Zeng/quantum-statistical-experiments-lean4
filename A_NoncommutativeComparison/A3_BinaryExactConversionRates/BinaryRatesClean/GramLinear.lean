import GramEstimates
import GramOps
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

variable {A B : Sq X.D}

theorem envelope_add (h : Ordinary c g) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    envelope c g X (A+B) ≤ envelope c g X A + envelope c g X B := by
  rw [← sub_le_iff_le_add]
  apply envelope_lower ha
  intro a pa
  rw [sub_le_iff_le_add,add_comm a,← sub_le_iff_le_add]
  exact envelope_lower hb (fun b pb => sub_le_iff_le_add.mpr (by rw [add_comm b]; exact (pa.add pb).upper h))

theorem envelope_le_scale (h : Ordinary c g) (ha : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    envelope c g X (t • A) ≤ t * envelope c g X A := by
  rw [← div_le_iff₀' ht]
  exact envelope_lower ha (fun a pa => (div_le_iff₀' ht).mpr ((pa.scale h ht.le).upper h))

theorem envelope_scale (h : Ordinary c g) (ha : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    envelope c g X (t • A) = t * envelope c g X A := by
  rcases ht.eq_or_lt with rfl|pos
  · rw [zero_smul,zero_mul,envelope_zero h]
  have p := envelope_le_scale (X:=X) h (ha.smul ht) (inv_pos.mpr pos)
  rw [inv_smul_smul₀ pos.ne',le_inv_mul_iff₀ pos] at p
  exact le_antisymm (envelope_le_scale h ha pos) p

theorem envelope_sum (h : Ordinary c g) {I : Type} (S : Finset I) {F : I → Sq X.D}
    (hf : ∀ i, (F i).PosSemidef) :
    envelope c g X (∑ i ∈ S, F i) ≤ ∑ i ∈ S, envelope c g X (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,envelope_zero h,le_refl]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (envelope_add h (hf i) (Matrix.posSemidef_sum S fun j _ => hf j)).trans
      (add_le_add le_rfl ih)

end RayForms
#print axioms RayForms.envelope_add
#print axioms RayForms.envelope_le_scale
#print axioms RayForms.envelope_scale
#print axioms RayForms.envelope_sum
