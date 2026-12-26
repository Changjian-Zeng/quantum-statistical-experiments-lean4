import SpectralReturn.HarmSquare

noncomputable section
namespace SpectralReturn
open Matrix BlockDiagMemory
open scoped ComplexOrder

namespace Harmonic
variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def pull (Φ : CPTPMap I O) (Z : Matrix O O ℂ) : Matrix I I ℂ :=
  ∑ k, (Φ.kraus k)ᴴ * Z * Φ.kraus k

theorem pull_star (Φ : CPTPMap I O) (Z : Matrix O O ℂ) :
    pull Φ Zᴴ = (pull Φ Z)ᴴ := by
  simp only [pull, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem pull_compl (Φ : CPTPMap I O) (Z : Matrix O O ℂ) :
    pull Φ (1-Z) = 1-pull Φ Z := by
  simp only [pull, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib,
    Φ.trace_preserving]

theorem pull_trace (Φ : CPTPMap I O) (A : Matrix I I ℂ) (Z : Matrix O O ℂ) :
    trace (Φ.apply A * Z) = trace (A * pull Φ Z) := by
  simp only [CPTPMap.apply, CPMap.apply, pull, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Φ.kraus k)]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq O] in
theorem residual (K : Matrix O I ℂ) (Z : Matrix O O ℂ) (W : Matrix I I ℂ) :
    (Z*K-K*W)ᴴ * (Z*K-K*W) =
    Kᴴ * (Zᴴ*Z)*K - Kᴴ*Zᴴ*K*W - Wᴴ*(Kᴴ*Z*K) + Wᴴ*(Kᴴ*K)*W := by
  simp only [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem schwarz (Φ : CPTPMap I O) (Z : Matrix O O ℂ) :
    (pull Φ (Zᴴ*Z) - (pull Φ Z)ᴴ * pull Φ Z).PosSemidef := by
  have e (W : Matrix I I ℂ) :
      ∑ k, (Z*Φ.kraus k - Φ.kraus k*W)ᴴ * (Z*Φ.kraus k - Φ.kraus k*W) =
      pull Φ (Zᴴ*Z) - pull Φ Zᴴ * W - Wᴴ * pull Φ Z +
      Wᴴ * (∑ k, (Φ.kraus k)ᴴ * Φ.kraus k) * W := by
    simp only [pull, Matrix.sum_mul, Matrix.mul_sum, residual, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  specialize e (pull Φ Z)
  rw [Φ.trace_preserving, Matrix.mul_one, pull_star, sub_add_cancel] at e
  rw [← e]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _

theorem pull_energy (Φ : CPTPMap I O) (a : Spec I) (Z : Matrix O O ℂ) :
    (trace (a.op * ((pull Φ Z)ᴴ * pull Φ Z))).re ≤ (trace (Φ.apply a.op * (Zᴴ*Z))).re := by
  rw [pull_trace, ← sub_nonneg, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub,
    spectral_trace]
  have hp := (schwarz Φ Z).conjTranspose_mul_mul_same a.U
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (a.nn i) (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1

end Harmonic

open Harmonic

theorem harmonic_mono {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (a b : Spec I) (c d : Spec O) (Φ : BlockDiagMemory.CPTPMap I O)
    (ha : Φ.apply a.op = c.op) (hb : Φ.apply b.op = d.op)
    {t : ℝ} (ht : 0 < t) : harm a b t ≤ harm c d t := by
  obtain ⟨Z, hz⟩ := attained c d ht
  refine le_trans (lower a b ht (pull Φ Z)) ?_
  rw [← hz, value, value]
  have aa := pull_energy Φ a (1-Z)ᴴ
  rw [pull_star, conjTranspose_conjTranspose, pull_compl, conjTranspose_conjTranspose, ha] at aa
  have bb := pull_energy Φ b Z
  rw [hb] at bb
  exact add_le_add aa (mul_le_mul_of_nonneg_left bb ht.le)

end SpectralReturn
