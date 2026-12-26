import FullWord

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory
set_option maxHeartbeats 750000

variable {D : Type}

theorem full_echo (Z : Sq D) (n : ℕ) :
    fullVec n (tensorPowerMat Z n) = (fun x : Fin n → D × D => ∏ i, Z (x i).2 (x i).1) := rfl

theorem full_echo_div (Z : Sq D) (d : ℝ) (n : ℕ) :
    (fun x : Fin n → D × D => ∏ i, Z (x i).2 (x i).1 / (d : ℂ)) =
      ((d : ℂ)^n)⁻¹ • fullVec n (tensorPowerMat Z n) := by
  rw [full_echo]
  funext x
  simp only [Finset.prod_mul_distrib,inv_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem full_echo_scale (Z : Sq D) (d : ℝ) (n : ℕ) :
    (fun x : Fin n → D × D => ∏ i, ((d : ℂ)⁻¹ • Z) (x i).2 (x i).1) =
      ((d : ℂ)^n)⁻¹ • fullVec n (tensorPowerMat Z n) := by
  simpa only [Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul] using full_echo_div Z d n

end TargetForms
#print axioms TargetForms.full_echo
#print axioms TargetForms.full_echo_div
#print axioms TargetForms.full_echo_scale