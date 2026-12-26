import PinnedRing
import PinnedScalar

noncomputable section
namespace PinnedRates
open JointGrid (OpenPowers Packet unitFactor)
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

variable {L : Type} {w : L → ℝ}

theorem scalar_packet_one (hw : OpenPowers w) :
    PairEq w (scalarPacket w 1) (Packet.one (Option L)) := by
  rw [scalar_packet_val w zero_lt_one]
  apply pair_move hw (Equiv.refl Unit)
  rintro (_|i)
  · change (1 : Sq Unit) = ((1 : ℝ≥0) : ℝ) • (1 : Sq Unit)
    rw [NNReal.coe_one, one_smul]
  · change (1 : Sq Unit) = unitFactor w (↑(1 : ℝ≥0)) i
    simp [unitFactor]

theorem scalar_action {D : Type} (c : ℝ) (A : Sq D) :
    (c • A).submatrix (Equiv.punitProd D) (Equiv.punitProd D) =
      (c • (1 : Sq Unit)) ⊗ₖ A := by
  rw [smul_kronecker]
  ext ⟨u,x⟩ ⟨v,y⟩ : 1
  rw [submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, kronecker_apply,
    Subsingleton.elim u v, Matrix.one_apply_eq, one_mul]
  rfl

theorem scalar_packet_act (hw : OpenPowers w) {c : ℝ≥0} (hc : 0 < c)
    (X : Packet (Option L)) :
    PairEq w ((scalarPacket w c).prod X) (scale w hc X) := by
  rw [scalar_packet_val w hc]
  apply pair_move hw (Equiv.punitProd X.D)
  rintro (_|i)
  · exact scalar_action c (X.val none)
  · exact scalar_action (exp (-w i * log c / 2)) (X.val (some i))

theorem scalar_packet_mul (hw : OpenPowers w) (a b : ℝ≥0) :
    PairEq w (scalarPacket w (a*b)) ((scalarPacket w a).prod (scalarPacket w b)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul, scalar_packet_zero]
    have c := packet_mul_comm hw (Packet.zero (Option L)) (scalarPacket w b)
    have z := packet_mul_zero hw (scalarPacket w b)
    exact ⟨z.2.trans c.2, c.1.trans z.1⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, scalar_packet_zero]
    have z := packet_mul_zero hw (scalarPacket w a)
    exact ⟨z.2, z.1⟩
  have pa : 0 < a := pos_iff_ne_zero.mpr ha
  have pb : 0 < b := pos_iff_ne_zero.mpr hb
  rw [scalar_packet_val w pa, scalar_packet_val w pb, scalar_packet_val w (mul_pos pa pb)]
  apply pair_move hw (Equiv.prodPUnit Unit).symm
  rintro (_|i)
  · ext ⟨⟩ ⟨⟩ : 1
    change ((a : ℝ) • (1 : Sq Unit)) () () * ((b : ℝ) • (1 : Sq Unit)) () () =
      ((↑(a*b : ℝ≥0) : ℝ) • (1 : Sq Unit)) () ()
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
      NNReal.coe_mul,Complex.ofReal_mul]
  · ext ⟨⟩ ⟨⟩ : 1
    change unitFactor w a i () () * unitFactor w b i () () =
      unitFactor w (↑(a*b : ℝ≥0)) i () ()
    simp only [unitFactor, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
      mul_one, ← Complex.ofReal_mul, ← exp_add, NNReal.coe_mul]
    rw [log_mul (NNReal.coe_pos.mpr pa).ne' (NNReal.coe_pos.mpr pb).ne']
    ring_nf

end PinnedRates

#print axioms PinnedRates.scalar_packet_one
#print axioms PinnedRates.scalar_action
#print axioms PinnedRates.scalar_packet_act
#print axioms PinnedRates.scalar_packet_mul
