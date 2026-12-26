import QuantumCommon.WaveProj

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

def waveReal (u v : F → ℂ) : ℝ := (star u ⬝ᵥ v).re

theorem wave_single {P Q : Matrix F F ℂ} (u v : F → ℂ) {w L : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hq : Q.IsHermitian) (hi : Q * Q = Q)
    (hp : waveNorm (P *ᵥ u)^2 ≤ w * waveNorm u ^ 2)
    (ha : waveReal (P *ᵥ u) (Q *ᵥ v) ≤ L * (waveNorm (P *ᵥ u) * waveNorm (Q *ᵥ v))) :
    waveReal (P *ᵥ u) (Q *ᵥ v) ≤ L * (waveNorm u * waveNorm v * Real.sqrt w) := by
  have hz : waveNorm (P *ᵥ u) ≤ waveNorm u * Real.sqrt w := by
    apply le_of_sq_le_sq _ (mul_nonneg (waveNorm_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt hw, mul_comm]
    exact hp
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hl)
  rw [mul_right_comm (waveNorm u) (waveNorm v)]
  exact mul_le_mul hz (wave_contract Q hq hi v) (waveNorm_nonneg _)
    (mul_nonneg (waveNorm_nonneg _) (Real.sqrt_nonneg _))

theorem wave_threshold {N c L : ℝ} (hl : 0 < L)
    (u v : I → F → ℂ) (P Q : I → Matrix F F ℂ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, (Q i).IsHermitian) (hi : ∀ i, Q i * Q i = Q i)
    (hp : ∀ i, waveNorm (P i *ᵥ u i)^2 ≤ w i * waveNorm (u i) ^ 2)
    (ha : ∀ i, waveReal (P i *ᵥ u i) (Q i *ᵥ v i) ≤
      L * (waveNorm (P i *ᵥ u i) * waveNorm (Q i *ᵥ v i)))
    (hs : L * (c*N) ≤ ∑ i, waveReal (P i *ᵥ u i) (Q i *ᵥ v i)) :
    c*N ≤ ∑ i, waveNorm (u i) * waveNorm (v i) * Real.sqrt (w i) := by
  apply le_of_mul_le_mul_left _ hl
  rw [Finset.mul_sum]
  exact hs.trans (Finset.sum_le_sum fun i _ =>
    wave_single _ _ (hw i) hl.le (hq i) (hi i) (hp i) (ha i))

end QuantumCommon
