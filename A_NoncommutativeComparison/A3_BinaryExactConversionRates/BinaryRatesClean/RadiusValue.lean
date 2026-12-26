import RadiusPositive
import CompressionOrder
import OrdinaryEnds

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid SingleSign Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem sym_tensor_le (h : Ordinary c g) (X : Packet L) (n : ℕ) :
    g (symPacket X n) ≤ g X ^ n := by
  refine le_trans ?_ (ordinary_power h X n).le
  refine isometric_order h (symPacket X n) (X.tensor n) (symColumn X.D n) (sym_iso X.D n)
    (fun i => ?_)
  let R := symColumn X.D n
  let A := symAct (X.val i) n
  let B := tensorPowerMat (X.val i) n
  have e : B * R = R * A := (sym_range (X.val i) n).symm
  have p : Rᴴ * B * R = A := (symAct_tensor (X.val i) n).symm
  refine compression_le (symAct_posDef (X.hp i) n).posSemidef
    (tensorPowerMat_posDef (X.hp i) n).posSemidef (sym_iso X.D n) p ?_
  change Rᴴ * (B*B) * R = A * A
  rw [Matrix.mul_assoc,Matrix.mul_assoc B,e,← Matrix.mul_assoc B,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,p]

theorem radius_value (h : Ordinary c g) (X : Packet L) :
    symRadius c g X ^ (∑ i, c i) ≤ g X := by
  simpa only [pow_one] using ((sym_maximum h X).1.2 1 one_pos).trans (sym_tensor_le h X 1)

theorem radius_empty (h : Ordinary c g) (X : Packet L) [IsEmpty X.D] :
    symRadius c g X = 0 := by
  refine le_antisymm ?_ (sym_nonneg h X)
  apply (rpow_le_rpow_iff (sym_nonneg h X) le_rfl h.degree).mp
  rw [zero_rpow h.degree.ne']
  exact (radius_value h X).trans_eq (ordinary_empty h X)

theorem radius_pos_iff (h : Ordinary c g) (X : Packet L) :
    0 < symRadius c g X ↔ Nonempty X.D := by
  constructor
  · intro p
    rcases isEmpty_or_nonempty X.D with e | e
    · exact (p.ne' (radius_empty h X)).elim
    exact e
  · intro _
    exact radius_pos h X

end CongruentForms
#print axioms CongruentForms.sym_tensor_le
#print axioms CongruentForms.radius_value
#print axioms CongruentForms.radius_empty
#print axioms CongruentForms.radius_pos_iff
