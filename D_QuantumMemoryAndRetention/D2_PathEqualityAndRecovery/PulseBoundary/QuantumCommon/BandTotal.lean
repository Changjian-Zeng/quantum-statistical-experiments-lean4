import QuantumCommon.BandSelect
import QuantumCommon.WaveCorners

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {n m r : ℕ} {I F J : Type} [Fintype I] [Fintype F]

def bandOut (L : SpinPieces n m r) (x : I → spinSpace n → ℂ)
    (i : I × SpinIndex n m r) := spinSpread L i.2 *ᵥ x i.1

theorem band_total (L : SpinPieces n m r) (x : I → spinSpace n → ℂ)
    (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (hx : ∀ i, waveNorm (x i) = 1) :
    ∑ i, waveNorm (bandOut L x i)^2 = Fintype.card I := by
  simp only [Fintype.sum_prod_type, bandOut, wave_kraus _ (spin_spread_full L hf),
    hx,one_pow, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

theorem band_project_sum (P : Matrix F F ℂ) (u : I → F → ℂ) (g : I → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) (hp : P.IsHermitian) (hi : P*P=P) :
    ∑ i, g i * waveNorm (P *ᵥ u i)^2 ≤ ∑ i, waveNorm (u i)^2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_of_le_one_left (sq_nonneg _) (hg i).2).trans
    (pow_le_pow_left₀ (waveNorm_nonneg _) (wave_contract P hp hi _) 2)

variable [DecidableEq F]

theorem band_complement (W : Matrix F F ℂ) (X : F → ℝ) (hw : Wᴴ * W = 1) (t : ℝ) :
    (1-waveBelow W X t).IsHermitian ∧
    (1-waveBelow W X t)*(1-waveBelow W X t)=1-waveBelow W X t := by
  obtain ⟨hh,hi⟩ := wave_below W X hw t
  exact ⟨Matrix.isHermitian_one.sub hh,by rw [Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,hi, sub_self,sub_zero]⟩

end QuantumCommon
