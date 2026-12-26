import QuantumCommon.WaveChannel
import QuantumCommon.WaveBasic
import QuantumCommon.PrefixProject

/-! Weighted output probabilities as traces of the full branch sum. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F G I J S Y : Type} [Fintype G] [Fintype J]

theorem wave_channel_smul (K : J → Matrix F G ℂ) (a : ℝ) (X : Matrix G G ℂ) :
    waveChannel K ((a : ℂ) • X) = (a : ℂ) • waveChannel K X := by
  simp only [waveChannel, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem wave_channel_mono [Fintype F] [DecidableEq F] [DecidableEq G]
    (K : J → Matrix F G ℂ) {X Z : Matrix G G ℂ} (h : X ≤ Z) :
    waveChannel K X ≤ waveChannel K Z := by
  refine Finset.sum_le_sum fun j _ => ?_
  have hm := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same
    (K j)
  rw [Matrix.mul_sub, Matrix.sub_mul] at hm
  exact sub_nonneg.mp hm.nonneg

theorem wave_outputs [Fintype F] [Fintype I] [Fintype S] [Fintype Y]
    (K : J → Matrix F G ℂ) (x : I → G → ℂ)
    (V : S → Matrix Y F ℂ) (P : S → Matrix Y Y ℂ) (g : S → ℝ)
    (hp : ∀ s, (P s).IsHermitian) (hi : ∀ s, P s * P s = P s) :
    ∑ r : I × J × S, g r.2.2 *
      waveNorm (P r.2.2 *ᵥ (V r.2.2 *ᵥ (K r.2.1 *ᵥ x r.1)))^2 =
      ∑ s, g s * (P s * (V s * waveChannel K (waveFrame x) * (V s)ᴴ)).trace.re := by
  simp only [Fintype.sum_prod_type, waveChannel, waveFrame, Matrix.mul_sum, Matrix.sum_mul,
    trace_sum, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [waveNorm_inner, ← prefix_move (hp s), Matrix.mulVec_mulVec _ (P s) (P s), hi]
  exact congrArg (fun z : ℂ => g s * z.re)
    (prefix_eval (P s) (V s *ᵥ (K j *ᵥ x i))).symm

end QuantumCommon
