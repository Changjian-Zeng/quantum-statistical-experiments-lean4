import FormBase
import OrdinaryLaw
import BranchFull

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid SingleSign JointLift WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {L D : Type} [Fintype D] [DecidableEq D] {X Y : L → Sq D}
    {w : L → ℝ} {f : Packet L → ℝ}

theorem expand_inverse {A B K : Sq D} (ha : A.PosDef) (hb : B.PosDef)
    (e : B = K * A * Kᴴ) : Kᴴ * B⁻¹ * K = A⁻¹ := by
  have a : K * A * (Kᴴ * B⁻¹) = 1 := by
    rw [← Matrix.mul_assoc,← e,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit)]
  have d := congrArg (fun M : Sq D => M * A⁻¹) (mul_eq_one_comm.mp a)
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),Matrix.mul_one,Matrix.one_mul] using d

theorem expand_gram (b : L) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (K : Sq D)
    (hk : 1 ≤ Kᴴ*K) (e : ∀ i, Y i = K * X i * Kᴴ) :
    ∃ U : Sq D, Uᴴ * U = 1 ∧
      (formAt b X b)ᴴ * formAt b X b ≤ (formAt b Y b * U)ᴴ * (formAt b Y b * U) ∧
      ∀ i, i ≠ b → (formAt b Y i * U)ᴴ * (formAt b Y i * U) =
        (formAt b X i)ᴴ * formAt b X i := by
  let U := (CFC.sqrt (Y b))⁻¹ * (K * CFC.sqrt (X b))
  have eu : CFC.sqrt (Y b) * U = K * CFC.sqrt (X b) := by
    unfold U
    rw [← Matrix.mul_assoc,form_root_mul_inv (hy b),Matrix.one_mul]
  have el : Uᴴ * CFC.sqrt (Y b) = CFC.sqrt (X b) * Kᴴ := by
    simpa only [conjTranspose_mul,form_root_self] using congrArg Matrix.conjTranspose eu
  refine ⟨U,?_,?_,?_⟩
  · have g : K * CFC.sqrt (X b) * (K * CFC.sqrt (X b))ᴴ = Y b := by
      rw [conjTranspose_mul,form_root_self,← Matrix.mul_assoc,
        Matrix.mul_assoc K,CFC.sqrt_mul_sqrt_self _ (hx b).posSemidef.nonneg,← e b]
    have inv : (CFC.sqrt (Y b))⁻¹ * CFC.sqrt (Y b) = 1 :=
      mul_eq_one_comm.mp (form_root_mul_inv (hy b))
    have q := (form_sqrt_pos (hy b)).inv.posSemidef.isHermitian.eq
    have e' : (CFC.sqrt (Y b))⁻¹ * Y b = CFC.sqrt (Y b) := by
      calc
        _ = (CFC.sqrt (Y b))⁻¹ * (CFC.sqrt (Y b) * CFC.sqrt (Y b)) := by
          rw [CFC.sqrt_mul_sqrt_self _ (hy b).posSemidef.nonneg]
        _ = _ := by rw [← Matrix.mul_assoc,inv,Matrix.one_mul]
    apply mul_eq_one_comm.mp
    unfold U
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (K * CFC.sqrt (X b)),
      g,e',q,form_root_mul_inv (hy b)]
  · rw [form_at_base,form_at_base,eu,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ]
    have h := (Matrix.le_iff.mp hk).conjTranspose_mul_mul_same (CFC.sqrt (X b))
    rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc,← Matrix.le_iff] at h
  · intro i hi
    rw [conjTranspose_mul,Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc (formAt b Y i)ᴴ,
      form_gram b hy hi,form_gram b hx hi]
    calc
      _ = (Uᴴ * CFC.sqrt (Y b)) * (Y i)⁻¹ * (CFC.sqrt (Y b) * U) := by
        simp only [Matrix.mul_assoc]
      _ = CFC.sqrt (X b) * (Kᴴ * (Y i)⁻¹ * K) * CFC.sqrt (X b) := by
        rw [el,eu]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [expand_inverse (hx i) (hy i) (e i)]

theorem expand_read {b : L} (hw : OpenPowers w) (r : Reading w f)
    (hb : w b < 0) (hs : ∀ i, i ≠ b → 0 < w i) :
    Expanding (fun P => f (factors b P)) := by
  intro E fe de A B ha hB K hk e
  obtain ⟨U,hu,hn,hc⟩ := expand_gram b ha hB K hk e
  let Φ : CPTPMap E E := {
    krausLen := 1
    kraus := fun _ => U
    trace_preserving := by rw [Fintype.sum_unique,hu] }
  refine r.mono ⟨Φ,fun i => ?_⟩
  change Full Φ (formAt b A i) (formAt b B i) (w i) 0
  refine (test_iff (hw i).2.1).mpr ?_
  intro I fi di T ht
  have act : (amp I Φ).apply T = ((1:Sq I) ⊗ₖ U) * T * ((1:Sq I) ⊗ₖ U)ᴴ := by
    rw [amp_sum]
    change (∑ _ : Fin 1, ((1:Sq I) ⊗ₖ U) * T * ((1:Sq I) ⊗ₖ U)ᴴ) = _
    rw [Fintype.sum_unique]
  rw [act,branch_weight]
  by_cases hi : i = b
  · subst i
    exact ⟨fun h => (hb.not_ge h.le).elim,fun _ => statistic_le_gram hn (hw b).2.1 ht⟩
  exact ⟨fun _ => statistic_le_gram (hc i hi).le (hw i).2.1 ht,
    fun h => ((hs i hi).not_ge h.le).elim⟩

end CongruentForms
#print axioms CongruentForms.expand_inverse
#print axioms CongruentForms.expand_gram
#print axioms CongruentForms.expand_read
