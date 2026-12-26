import QuantumCommon.WinMix
import QuantumCommon.WinDpi

/-! The two equations use the same auxiliary projections on both sides.
The comparison retains the zero-weight and zero-shift terms. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1700000

variable {U V W : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}
    {S D : Sq W} {α β : W → ℝ} {E H : W → Sq W}

theorem winMix_test (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hJ : Jᴴ * J = 1) (hL : Lᴴ * L = 1)
    (hs : S.PosSemidef) (hd : D.PosSemidef)
    (hS : WinProj S α E) (hD : WinProj D β H)
    (h : Exact (fun i : Fin 2 => ![A,J * Jᴴ] i ⊗ₖ ![D,S] i)
      (fun i => ![B,L * Lᴴ] i ⊗ₖ ![D,S] i)) (v : ℝ) (hv : 0 < v) :
    (∑ i, ∑ j, (α i * (H j * E i).trace.re) * winRead B L (v * (β j / α i))) ≤
      ∑ i, ∑ j, (α i * (H j * E i).trace.re) * winRead A J (v * (β j / α i)) := by
  obtain ⟨T,hT⟩ := h
  have ht : T.apply ((J * Jᴴ) ⊗ₖ S) = (L * Lᴴ) ⊗ₖ S := hT 1
  have ht' : T.apply (A ⊗ₖ D) = B ⊗ₖ D := hT 0
  have hj : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hl : L * Lᴴ * (L * Lᴴ) = L * Lᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul]
  have he := winDpi (Y := winMix B (L * Lᴴ) α β E H v) T
    ((posSemidef_self_mul_conjTranspose J).kronecker hs) (hA.kronecker hd) hv
    (winMix_solve hA hj hS hD hv.le)
    (by rw [ht,ht']; exact winMix_solve hB hl hS hD hv.le)
  rwa [ht,winMix_score hB hL hS hD hv.le,winMix_score hA hJ hS hD hv.le] at he

end QuantumCommon
