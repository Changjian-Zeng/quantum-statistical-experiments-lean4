import QuantumCommon.BinUnitary
import QuantumCommon.BinInterpolation

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

variable {V : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {A : Sq U} {B : Sq V} {J : Matrix U I ℂ} {L : Matrix V I ℂ}

/-- The spectral comparison is imposed on the actual matrices to interpolate,
including any prescribed scalar dilation of the second matrix. -/
def BinScreen (A : Sq U) (B : Sq V) (J : Matrix U I ℂ) (L : Matrix V I ℂ)
    (K : ℕ) : Prop :=
  ∃ (hA : A.PosDef) (hB : B.PosDef) (a : U → ℕ) (b : V → ℕ) (r : ℝ),
    0 < r ∧ (∀ i, a i ≤ K) ∧ (∀ i, b i ≤ K) ∧
    (∀ i, 2^a i * r ≤ (hA.1.eigenvalues i)⁻¹) ∧
    (∀ i, (hB.1.eigenvalues i)⁻¹ ≤ 2^b i * r) ∧
    BinInterval (binEffects ((hA.1.eigenvectorUnitary : Sq U)ᴴ * J))
      (binEffects ((hB.1.eigenvectorUnitary : Sq V)ᴴ * L)) a b

theorem binScreen_test {K N : ℕ} (hJ : Jᴴ * J = 1) (hL : Lᴴ * L = 1)
    (h : BinScreen A B J L K) (hN : 3*K*(K-1)*(K-2) ≤ N+2)
    (t : ℝ) (ht : 0 < t) :
    (binTest N A J t - binTest N B L t).PosDef := by
  obtain ⟨hA,hB,a,b,r,hr,ha,hb,hx,hy,hi⟩ := h
  rw [binTest_spectrum N hA.1, binTest_spectrum N hB.1]
  refine binTensor_test ?_ ?_ hA.eigenvalues_pos hB.eigenvalues_pos hr ha hb hx hy hi
    (binSlope_fine K N hN) t ht
  · have e : (hA.1.eigenvectorUnitary : Sq U) * (hA.1.eigenvectorUnitary : Sq U)ᴴ = 1 :=
      Unitary.coe_mul_star_self _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ J, e, Matrix.one_mul, hJ]
  · have e : (hB.1.eigenvectorUnitary : Sq V) * (hB.1.eigenvectorUnitary : Sq V)ᴴ = 1 :=
      Unitary.coe_mul_star_self _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ L, e, Matrix.one_mul, hL]

theorem binScreen_contract [Fintype I] {K N : ℕ} (hJ : Jᴴ * J = 1) (hL : Lᴴ * L = 1)
    (h : BinScreen A B J L K) (hN : 3*K*(K-1)*(K-2) ≤ N+2) :
    ∃ T : Matrix (V × Fin (N+1)) (U × Fin (N+1)) ℂ,
      T * binLift N J = binLift N L ∧ (1 - T * Tᴴ).PosSemidef ∧
      (binProduct N B - T * binProduct N A * Tᴴ).PosSemidef := by
  obtain ⟨hA,hB,_⟩ := id h
  have hx := hA.posSemidef.kronecker (binAux_state N).1.posSemidef
  have hy := hB.posSemidef.kronecker (binAux_state N).1.posSemidef
  exact (binInterpolation (V := binLift N L) hx hy ((binLift_gram N J).trans hJ)).mp
    (fun t ht => (binScreen_test hJ hL h hN t ht).posSemidef)

end QuantumCommon
