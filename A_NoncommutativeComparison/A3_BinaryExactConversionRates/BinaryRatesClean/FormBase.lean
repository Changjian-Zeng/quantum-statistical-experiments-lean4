import ReadingConclusion

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {L D : Type} [Fintype D] [DecidableEq D] {A B : Sq D} {X Y : L → Sq D}

theorem form_sqrt_pos (h : A.PosDef) : (CFC.sqrt A).PosDef := by
  apply (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr
  apply isUnit_of_mul_isUnit_left (y := CFC.sqrt A)
  rw [CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]
  exact h.isUnit

theorem form_root_self (A : Sq D) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq

theorem form_root_gram (h : A.PosDef) : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  rw [form_root_self,CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]

theorem form_root_mul_inv (h : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (form_sqrt_pos h).isUnit)

theorem form_inv_le (ha : A.PosDef) (hb : B.PosDef) (le : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have pa := (Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit
  have pb := (Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit
  have eq := (ha.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)).add
    ((Matrix.le_iff.mp le).conjTranspose_mul_mul_same B⁻¹)
  rw [conjTranspose_sub,ha.posSemidef.inv.isHermitian.eq,hb.posSemidef.inv.isHermitian.eq,
    Matrix.sub_mul,Matrix.nonsing_inv_mul _ pa,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_assoc B⁻¹ A A⁻¹, Matrix.mul_nonsing_inv _ pa,
    Matrix.mul_one,Matrix.mul_sub,Matrix.nonsing_inv_mul _ pb,Matrix.sub_mul,
    Matrix.one_mul] at eq
  apply Matrix.le_iff.mpr
  convert eq using 1
  abel

theorem form_sandwich_pos (ha : A.PosDef) (hb : B.PosDef) :
    (CFC.sqrt A * B⁻¹ * CFC.sqrt A).PosDef := by
  have d := form_sqrt_pos ha
  have ps := hb.posSemidef.inv.conjTranspose_mul_mul_same (CFC.sqrt A)
  rw [form_root_self] at ps
  exact ps.posDef_iff_isUnit.mpr ((d.isUnit.mul hb.inv.isUnit).mul d.isUnit)

def formAt (b : L) (X : L → Sq D) (i : L) : Sq D := by
  classical
  exact if i = b then CFC.sqrt (X b)
    else CFC.sqrt (CFC.sqrt (X b) * (X i)⁻¹ * CFC.sqrt (X b))

theorem form_at_base (b : L) (X : L → Sq D) : formAt b X b = CFC.sqrt (X b) := by
  simp [formAt]

theorem form_at_other (b : L) (X : L → Sq D) {i : L} (hi : i ≠ b) :
    formAt b X i = CFC.sqrt (CFC.sqrt (X b) * (X i)⁻¹ * CFC.sqrt (X b)) := by
  simp [formAt,hi]

theorem form_pos (b : L) (hx : ∀ i, (X i).PosDef) (i : L) : (formAt b X i).PosDef := by
  by_cases hi : i = b
  · rw [hi,form_at_base]
    exact form_sqrt_pos (hx b)
  · rw [form_at_other b X hi]
    exact form_sqrt_pos (form_sandwich_pos (hx b) (hx i))

def factors (b : L) (P : Packet L) : Packet L where
  D := P.D
  val := formAt b P.val
  hp := form_pos b P.hp

theorem form_same (b : L) (_hx : ∀ i, (X i).PosDef) (_hy : ∀ i, (Y i).PosDef)
    (eq : X b = Y b) : formAt b X b = formAt b Y b := by
  rw [form_at_base,form_at_base,eq]

theorem form_gram (b : L) (hx : ∀ i, (X i).PosDef) {i : L} (hi : i ≠ b) :
    (formAt b X i)ᴴ * formAt b X i = CFC.sqrt (X b) * (X i)⁻¹ * CFC.sqrt (X b) := by
  rw [form_at_other b X hi,form_root_gram (form_sandwich_pos (hx b) (hx i))]

theorem form_decrease (b : L) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (eq : X b = Y b) (le : ∀ i, i ≠ b → X i ≤ Y i) :
    ∀ i, (formAt b Y i)ᴴ * formAt b Y i ≤ (formAt b X i)ᴴ * formAt b X i := by
  intro i
  by_cases hi : i = b
  · rw [hi,form_same b hx hy eq]
  rw [form_gram b hx hi,form_gram b hy hi,eq]
  have h := (Matrix.le_iff.mp (form_inv_le (hx i) (hy i) (le i hi))).conjTranspose_mul_mul_same
    (CFC.sqrt (Y b))
  rwa [form_root_self,Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at h

theorem form_contract (ha : A.PosDef) (hb : B.PosDef) (le : A ≤ B) :
    let K := (CFC.sqrt B)⁻¹ * CFC.sqrt A
    IsUnit K ∧ Kᴴ*K ≤ 1 ∧ CFC.sqrt B * K = CFC.sqrt A := by
  intro K
  have hp := form_sqrt_pos hb
  have e : CFC.sqrt B * K = CFC.sqrt A := by
    rw [show K = (CFC.sqrt B)⁻¹ * CFC.sqrt A from rfl,← Matrix.mul_assoc,form_root_mul_inv hb,Matrix.one_mul]
  refine ⟨hp.inv.isUnit.mul (form_sqrt_pos ha).isUnit,?_,e⟩
  have gram (T : Sq D) (ht : T.PosDef) : CFC.sqrt T * T⁻¹ * CFC.sqrt T = 1 := by
    have eq : CFC.sqrt T * (CFC.sqrt T * T⁻¹) = 1 := by
      rw [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ ht.posSemidef.nonneg,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit)]
    exact mul_eq_one_comm.mp eq
  have h := (Matrix.le_iff.mp (form_inv_le ha hb le)).conjTranspose_mul_mul_same (CFC.sqrt A)
  rw [form_root_self,Matrix.mul_sub,Matrix.sub_mul,gram A ha,← Matrix.le_iff] at h
  have kg : CFC.sqrt A * B⁻¹ * CFC.sqrt A = Kᴴ * K := by
    have el : Kᴴ * CFC.sqrt B = CFC.sqrt A := by
      simpa only [conjTranspose_mul,form_root_self] using congrArg Matrix.conjTranspose e
    calc
      _ = (Kᴴ * CFC.sqrt B) * B⁻¹ * (CFC.sqrt B * K) := by rw [el,e]
      _ = Kᴴ * (CFC.sqrt B * B⁻¹ * CFC.sqrt B) * K := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram B hb,Matrix.mul_one]
  rwa [kg] at h

theorem form_change (b : L) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (same : ∀ i, i ≠ b → X i = Y i) (le : X b ≤ Y b) :
    let K := (CFC.sqrt (Y b))⁻¹ * CFC.sqrt (X b)
    IsUnit K ∧ Kᴴ*K ≤ 1 ∧ ∀ i, (formAt b Y i * K)ᴴ * (formAt b Y i * K) =
      (formAt b X i)ᴴ * formAt b X i := by
  intro K
  obtain ⟨ku,kp,ke⟩ : IsUnit K ∧ Kᴴ*K ≤ 1 ∧ CFC.sqrt (Y b) * K = CFC.sqrt (X b) :=
    form_contract (hx b) (hy b) le
  refine ⟨ku,kp,?_⟩
  intro i
  by_cases hi : i = b
  · rw [hi,form_at_base,form_at_base,ke]
  have kl : Kᴴ * CFC.sqrt (Y b) = CFC.sqrt (X b) := by
    simpa only [conjTranspose_mul,form_root_self] using congrArg Matrix.conjTranspose ke
  rw [conjTranspose_mul,Matrix.mul_assoc Kᴴ,← Matrix.mul_assoc (formAt b Y i)ᴴ,
    form_gram b hy hi,form_gram b hx hi,same i hi,Matrix.mul_assoc _ (CFC.sqrt (Y b)),
    ke,← Matrix.mul_assoc,← Matrix.mul_assoc,kl]

end CongruentForms
#print axioms CongruentForms.form_sqrt_pos
#print axioms CongruentForms.form_root_self
#print axioms CongruentForms.form_root_gram
#print axioms CongruentForms.form_root_mul_inv
#print axioms CongruentForms.form_inv_le
#print axioms CongruentForms.form_sandwich_pos
#print axioms CongruentForms.formAt
#print axioms CongruentForms.form_at_base
#print axioms CongruentForms.form_at_other
#print axioms CongruentForms.form_pos
#print axioms CongruentForms.factors
#print axioms CongruentForms.form_same
#print axioms CongruentForms.form_gram
#print axioms CongruentForms.form_decrease
#print axioms CongruentForms.form_contract
#print axioms CongruentForms.form_change