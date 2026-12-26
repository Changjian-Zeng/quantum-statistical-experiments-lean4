import PerturbBase
import BoundScale
import RayTensor

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory RayForms JointGrid CongruentForms
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 1050000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem branch_filter (h : Ordinary c g) (X Y : Packet L) (n : ℕ)
    (U : Matrix (Fin n → Y.D) ↥(typeSet X.D n) ℂ) (s : L → ℝ) (nn : ∀ i, 0 ≤ s i)
    (order : ∀ i, U * symAct (X.val i) n * Uᴴ ≤ s i • tensorPowerMat (Y.val i) n)
    (F : Sq ↥(typeSet X.D n)) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hf : ∀ i, F * symAct (X.val i) n * Fᴴ ≤ t • symAct (X.val i) n) :
    ∃ f : Branch (symPacket X n), f.gram = (1 / a) • ((U * F)ᴴ * (U * F)) ∧
      f.val c g = (1 / a * t) * weightFactor c s * (symRadius c g Y) ^ n := by
  have le (i : L) : (U * F) * symAct (X.val i) n * (U * F)ᴴ ≤
      (t * s i) • tensorPowerMat (Y.val i) n := by
    have k := (Matrix.le_iff.mp (hf i)).mul_mul_conjTranspose_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.smul_mul] at k
    have r := k.trans (smul_le_smul_of_nonneg_left (order i) ht.le)
    simpa only [conjTranspose_mul, Matrix.mul_assoc, smul_smul] using r
  let R : Branch (symPacket X n) :=
    ⟨Y.tensor n, U * F, fun i => t * s i, fun i => mul_nonneg ht.le (nn i), le⟩
  have hp := inv_pos.mpr ha
  refine ⟨R.stretch hp.le, perturb_scale U F ha, ?_⟩
  have eq : weightFactor c (fun i => t * s i) = weightFactor c (fun _ => t) * weightFactor c s := by
    unfold weightFactor
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Real.mul_rpow ht.le (nn i)
  rw [Branch.stretch_val h R hp]
  change a⁻¹ * (weightFactor c (fun i => t * s i) * symRadius c g (Y.tensor n)) = _
  rw [eq, weight_const h.degree ht, radius_tensor h Y n, one_div]
  ring

end NearForms

#print axioms NearForms.branch_filter
