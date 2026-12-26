import GramPositive
import GramEstimates

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X : Packet L}

theorem envelope_box (h : Ordinary c g) {Q : Sq X.D} (hq : Q.PosDef)
    (le : Q ≤ (2:ℝ) • (1:Sq X.D)) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (low : ∀ i, m • (1:Sq X.D) ≤ X.val i) (up : ∀ i, X.val i ≤ M • (1:Sq X.D)) :
    envelope c g X Q ≤ (2*M/m) * symRadius c g X := by
  let V := CFC.sqrt Q
  have pos : 0 < 2*M/m := by positivity
  have eq : V * Vᴴ = Q := by
    rw [form_root_self,CFC.sqrt_mul_sqrt_self _ hq.posSemidef.nonneg]
  have act (i : L) : V * X.val i * Vᴴ ≤ (2*M/m) • X.val i := by
    have cmp := (Matrix.le_iff.mp (up i)).mul_mul_conjTranspose_same V
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,eq] at cmp
    have lower := smul_le_smul_of_nonneg_left (low i) pos.le
    rw [smul_smul,div_mul_cancel₀ _ hm.ne'] at lower
    conv_lhs at lower => rw [mul_comm (2:ℝ) M,← smul_smul]
    exact (cmp.trans (smul_le_smul_of_nonneg_left le hM.le)).trans lower
  let u : Branch X := ⟨X,V,fun _ => 2*M/m,fun _ => pos.le,act⟩
  have gram : u.gram = Q := form_root_gram hq
  have bound := envelope_branch h u
  rw [gram] at bound
  simpa only [Branch.val,u,weight_const h.degree pos] using bound

end RayForms
#print axioms RayForms.envelope_box
