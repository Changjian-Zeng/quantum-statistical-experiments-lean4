import PinRevRows

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

variable {A B C T : Sq D}

theorem identity_form (hb : B.PosDef) : (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹ = 1 := by
  calc
    _ = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B) * (CFC.sqrt B)⁻¹ := by
      rw [CFC.sqrt_mul_sqrt_self B hb.posSemidef.nonneg]
    _ = _ := by rw [← Matrix.mul_assoc,mul_eq_one_comm.mp (form_root_mul_inv hb),
      Matrix.one_mul,form_root_mul_inv hb]

def reverseOp (A B : Sq D) := CFC.sqrt A * (CFC.sqrt B)⁻¹

theorem reverse_op (ha : A.PosDef) (hb : B.PosDef) (h : A ≤ B) :
    (reverseOp A B)ᴴ * reverseOp A B ≤ 1 ∧ reverseOp A B * B * (reverseOp A B)ᴴ = A := by
  have g : (reverseOp A B)ᴴ = (CFC.sqrt B)⁻¹ * CFC.sqrt A := by
    rw [reverseOp,conjTranspose_mul,form_root_self,(form_sqrt_pos hb).inv.isHermitian.eq]
  rw [g,reverseOp]
  constructor
  · have l := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (CFC.sqrt B)⁻¹
    rw [(form_sqrt_pos hb).inv.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,identity_form hb,
      ← Matrix.le_iff] at l
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (CFC.sqrt A) (CFC.sqrt A),
      CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg]
    exact l
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc (CFC.sqrt A),Matrix.mul_assoc (CFC.sqrt A),
      identity_form hb,Matrix.mul_one,CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg]

theorem reverse_gram (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) (ht : T.PosDef)
    (h : C ≤ T) :
    (restored A C * reverseOp A B)ᴴ * (restored A C * reverseOp A B) ≤
      (restored B T)ᴴ * restored B T := by
  have m := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (CFC.sqrt B)⁻¹
  rw [(form_sqrt_pos hb).inv.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at m
  have a : (CFC.sqrt A)⁻¹ * reverseOp A B = (CFC.sqrt B)⁻¹ := by
    rw [reverseOp,← Matrix.mul_assoc,mul_eq_one_comm.mp (form_root_mul_inv ha),Matrix.one_mul]
  have b : (reverseOp A B)ᴴ * (CFC.sqrt A)⁻¹ = (CFC.sqrt B)⁻¹ := by
    simpa only [conjTranspose_mul,(form_sqrt_pos ha).inv.isHermitian.eq,
      (form_sqrt_pos hb).inv.isHermitian.eq] using congrArg Matrix.conjTranspose a
  unfold restored
  rw [conjTranspose_mul,Matrix.mul_assoc (reverseOp A B)ᴴ,
    ← Matrix.mul_assoc (CFC.sqrt _)ᴴ,form_root_gram (surround (form_sqrt_pos ha).inv hc),
    form_root_gram (surround (form_sqrt_pos hb).inv ht),Matrix.mul_assoc _ (CFC.sqrt A)⁻¹,a,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,b]
  exact m

theorem restore_order {f : Packet (Option L) → ℝ} (hw : OpenPowers w) (r : Reverse w f)
    {X Y : Option (Active w) → Sq D} (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (h : ∀ i, X i ≤ Y i) :
    f (restore w (packetOf X hx)) ≤ f (restore w (packetOf Y hy)) := by
  obtain ⟨k,e⟩ := reverse_op (hx none) (hy none) (h none)
  apply contract_order hw r (rows_pos hx) (rows_pos hy) k e
  intro i hi
  rw [row_some i hi,row_some i hi]
  exact reverse_gram (hx _) (hy _) (hx _) (hy _) (h _)

end PinRev
#print axioms PinRev.identity_form
#print axioms PinRev.reverseOp
#print axioms PinRev.reverse_op
#print axioms PinRev.reverse_gram
#print axioms PinRev.restore_order