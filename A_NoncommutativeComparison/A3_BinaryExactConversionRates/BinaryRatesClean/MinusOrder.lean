import FormBase
import ContractionRead
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}

variable [Fintype L] [DecidableEq L] {b : L} {X Y : L → Sq D}

theorem minus_mono (hw : OpenPowers w) (r : Reading w f)
    (hb : w b < 0) (hp : 0 < coeff w f b) (hs : ∀ i, i ≠ b → 0 < w i)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (le : ∀ i, X i ≤ Y i) :
    f (factors b (packetOf X hx)) ≤ f (factors b (packetOf Y hy)) := by
  let Z := fun i => if i = b then Y b else X i
  have hz (i : L) : (Z i).PosDef := by
    by_cases e : i = b
    · simpa only [Z,ite_eq_left e] using hy b
    · simpa only [Z,ite_eq_right e] using hx i
  have z : Z b = Y b := ite_eq_left rfl
  have off (i : L) (h : i ≠ b) : X i = Z i := (ite_eq_right h).symm
  obtain ⟨_,k,h⟩ := form_change b hx hz off ((le b).trans_eq z.symm)
  have a := contraction_read hw r hb hp hs (form_pos b hx) (form_pos b hz)
    k (h b).symm.le (fun i _ => (h i).le)
  have dec := form_decrease b hz hy z (fun i e => (off i e).symm.trans_le (le i))
  have id : (1:Sq D)ᴴ*1 ≤ 1 := by simp
  have base := form_same b hz hy z
  have c := contraction_read hw r hb hp hs (form_pos b hz) (form_pos b hy)
    id (by rw [Matrix.mul_one,base]) (fun i _ => by rw [Matrix.mul_one]; exact dec i)
  exact a.trans c

end CongruentForms
#print axioms CongruentForms.minus_mono
