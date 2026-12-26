import PacketLaws
import UnitScalar

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}

def unitPacket (w : L → ℝ) (c : ℝ) : Packet L where
  D := Unit
  val := unitFactor w c
  hp := fun _ => Matrix.PosDef.one.smul (exp_pos _)

def scalarPacket (w : L → ℝ) (c : ℝ≥0) : Packet L :=
  if c = 0 then Packet.zero L else unitPacket w c

def Packet.scale (w : L → ℝ) (c : ℝ≥0) (X : Packet L) : Packet L where
  D := X.D
  val := fun i => exp (-w i * log c / 2) • X.val i
  hp := fun i => (X.hp i).smul (exp_pos _)

theorem scalar_packet_val (w : L → ℝ) {c : ℝ≥0} (hc : 0 < c) :
    scalarPacket w c = unitPacket w c :=
  ite_eq_right hc.ne'

theorem scalar_packet_zero (w : L → ℝ) : scalarPacket w 0 = Packet.zero L :=
  ite_eq_left rfl

theorem scalar_packet_one (w : L → ℝ) : scalarPacket w 1 = Packet.one L := by
  rw [scalar_packet_val w zero_lt_one,NNReal.coe_one]
  have h : unitFactor w 1 = fun _ => (1:Sq Unit) := by
    funext i
    simp [unitFactor]
  unfold unitPacket Packet.one
  congr

theorem scalar_packet_act (hw : OpenPowers w) {c : ℝ≥0} (hc : 0 < c) (X : Packet L) :
    Equivalent w ((scalarPacket w c).prod X) (Packet.scale w c X) := by
  rw [scalar_packet_val w hc]
  apply equiv_move hw (Equiv.punitProd X.D)
  intro i
  change (exp (-w i * log c / 2) • X.val i).submatrix
    (Equiv.punitProd X.D) (Equiv.punitProd X.D) = unitFactor w c i ⊗ₖ X.val i
  rw [unitFactor,smul_kronecker]
  ext ⟨u,x⟩ ⟨v,y⟩ : 1
  rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
    Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
  rfl

theorem scalar_packet_mul (hw : OpenPowers w) (a b : ℝ≥0) :
    Equivalent w (scalarPacket w (a*b)) ((scalarPacket w a).prod (scalarPacket w b)) := by
  rcases eq_or_ne a 0 with rfl|ha
  · rw [zero_mul,scalar_packet_zero]
    have c := packet_mul_comm hw (Packet.zero L) (scalarPacket w b)
    have z := packet_mul_zero hw (scalarPacket w b)
    exact ⟨z.2.trans c.2,c.1.trans z.1⟩
  rcases eq_or_ne b 0 with rfl|hb
  · rw [mul_zero,scalar_packet_zero]
    exact (packet_mul_zero hw (scalarPacket w a)).symm
  have pa : 0 < a := pos_iff_ne_zero.mpr ha
  have pb : 0 < b := pos_iff_ne_zero.mpr hb
  have e := scalar_packet_act hw pa (scalarPacket w b)
  rw [scalar_packet_val w pb] at e
  rw [scalar_packet_val w pb,scalar_packet_val w (mul_pos pa pb)]
  have eq : unitFactor w (↑(a*b : ℝ≥0)) =
      (Packet.scale w a (unitPacket w b)).val := by
    funext i
    change unitFactor w _ i = exp (-w i * log a / 2) • unitFactor w b i
    rw [unitFactor,unitFactor,smul_smul,← exp_add,NNReal.coe_mul,
      log_mul (show (a:ℝ) ≠ 0 from (NNReal.coe_pos.mpr pa).ne')
        (show (b:ℝ) ≠ 0 from (NNReal.coe_pos.mpr pb).ne')]
    ring_nf
  unfold Equivalent
  change Across w (unitFactor w _) _ ∧ Across w _ (unitFactor w _)
  rw [eq]
  exact e.symm

theorem scalar_packet_add (hw : OpenPowers w) (hf : FlagLaw w) (a b : ℝ≥0) :
    Equivalent w (scalarPacket w (a+b)) ((scalarPacket w a).sum (scalarPacket w b)) := by
  rcases eq_or_ne a 0 with rfl|ha
  · rw [zero_add,scalar_packet_zero]
    have c := packet_add_comm hw (Packet.zero L) (scalarPacket w b)
    have z := packet_add_zero hw (scalarPacket w b)
    exact ⟨z.2.trans c.2,c.1.trans z.1⟩
  rcases eq_or_ne b 0 with rfl|hb
  · rw [add_zero,scalar_packet_zero]
    exact (packet_add_zero hw (scalarPacket w a)).symm
  have pa : 0 < a := pos_iff_ne_zero.mpr ha
  have pb : 0 < b := pos_iff_ne_zero.mpr hb
  rw [scalar_packet_val w pa,scalar_packet_val w pb,scalar_packet_val w (add_pos pa pb),
    NNReal.coe_add]
  exact (hf a b pa pb).symm

end JointGrid
#print axioms JointGrid.unitPacket
#print axioms JointGrid.scalarPacket
#print axioms JointGrid.Packet.scale
#print axioms JointGrid.scalar_packet_val
#print axioms JointGrid.scalar_packet_zero
#print axioms JointGrid.scalar_packet_one
#print axioms JointGrid.scalar_packet_act
#print axioms JointGrid.scalar_packet_mul
#print axioms JointGrid.scalar_packet_add
