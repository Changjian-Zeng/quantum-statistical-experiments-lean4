import QuantumCommon.AtForwardJoin
import QuantumCommon.JdRepairScale

/-! Columns for preparation with a side ray and for a single output tag. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2000000

variable {I H O : Type} [Fintype I] [Fintype H] [Fintype O]

def atForwardSource (z : H → ℂ) (S : Sq I) : Matrix (H × I) I ℂ :=
  Matrix.of fun x y => z x.1 * S x.2 y

theorem atForward_sourceGram (z w : H → ℂ) (S T : Sq I) :
    (atForwardSource z S)ᴴ * atForwardSource w T = (star z ⬝ᵥ w) • (Sᴴ * T) := by
  ext x y : 1
  simp only [Matrix.mul_apply, conjTranspose_apply, atForwardSource, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, star_mul,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype H] in
theorem atForward_sourceOut (z : H → ℂ) (S Z : Sq I) :
    atForwardSource z S * Z * (atForwardSource z S)ᴴ = vecProj z ⊗ₖ (S * Z * Sᴴ) := by
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  simp only [Matrix.mul_apply, conjTranspose_apply, atForwardSource, Matrix.of_apply,
    kronecker_apply, vecProj_apply, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype H] in
theorem atForward_source (z : H → ℂ) {S Z : Sq I}
    (hs : S.IsHermitian) (hz : Z.IsHermitian) (he : S * Z = Z) :
    atForwardSource z S * Z * (atForwardSource z S)ᴴ = vecProj z ⊗ₖ Z := by
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, hz.eq, hs.eq] at hh
  rw [atForward_sourceOut, hs.eq, he, hh]

/-- The tag cost is placed in the output vector before forming the columns. -/
def atForwardColumn (p : ℝ) (e : Fin 2 → O → ℂ) (W : Fin 2 → Sq I)
    (x : I) (i : Fin 2) : Matrix O I ℂ :=
  columns (jdGramLoss (fun j => (Real.sqrt p : ℂ) • e j)
    (assemble (δ := fun _ : Fin 2 => I) W) x) i

theorem atForward_tagGram {p : ℝ} (hp : 0 ≤ p) (e : Fin 2 → O → ℂ)
    (W : Fin 2 → Sq I) (i j : Fin 2) :
    (∑ x, (atForwardColumn p e W x i)ᴴ * atForwardColumn p e W x j) =
      (p:ℂ) • ((star (e i) ⬝ᵥ e j) • ((W i)ᴴ * W j)) := by
  ext a b : 1
  have h := jdGram_loss (fun t => (Real.sqrt p : ℂ) • e t)
    (assemble (δ := fun _ : Fin 2 => I) W) ⟨i,a⟩ ⟨j,b⟩
  rw [jdRepair_scaleDot _ _ hp,mul_assoc] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  exact h

omit [Fintype O] in
theorem atForward_tagOut {p : ℝ} (hp : 0 ≤ p) (e : Fin 2 → O → ℂ)
    (W : Fin 2 → Sq I) (i : Fin 2) (Z : Sq I) :
    (∑ x, atForwardColumn p e W x i * Z * (atForwardColumn p e W x i)ᴴ) =
      ((p:ℂ) * (W i * Z * (W i)ᴴ).trace) • vecProj (e i) := by
  have h := jdGram_loss_output (fun t => (Real.sqrt p : ℂ) • e t)
    (assemble (δ := fun _ : Fin 2 => I) W) i Z
  rw [jdRepair_scaleProj _ hp, smul_smul, mul_comm] at h
  exact h

end QuantumCommon
