import QuantumCommon.WaveBranch

/-! Composing three complete families of rectangular operators. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {F G H D I J L : Type}

def waveRefine [Fintype F] [Fintype G] (K : J → Matrix F G ℂ)
    (U : I → Matrix G H ℂ) (V : L → Matrix D F ℂ) :
    I × J × L → Matrix D H ℂ := fun r => V r.2.2 * K r.2.1 * U r.1

variable [Fintype F] [Fintype G] [Fintype D] [Fintype J] [Fintype L]
    [DecidableEq F] [DecidableEq G]

omit [Fintype G] in
private theorem wave_compose (K : J → Matrix F G ℂ) (V : L → Matrix D F ℂ)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (hv : ∑ l, (V l)ᴴ * V l = 1) :
    ∑ r : J × L, (V r.2 * K r.1)ᴴ * (V r.2 * K r.1) = 1 := by
  rw [Fintype.sum_prod_type, ← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (l) : (V l * K j)ᴴ * (V l * K j) = (K j)ᴴ * ((V l)ᴴ * V l * K j) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [he]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, hv, Matrix.one_mul]

theorem wave_refine [Fintype H] [Fintype I] [DecidableEq H] {k : ℕ}
    (K : J → Matrix F G ℂ) (U : I → Matrix G H ℂ) (V : L → Matrix D F ℂ)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (hk : ∀ j, (K j).rank ≤ k)
    (hu : ∑ i, (U i)ᴴ * U i = 1) (hv : ∑ l, (V l)ᴴ * V l = 1) :
    (∑ r, (waveRefine K U V r)ᴴ * waveRefine K U V r = 1) ∧
      ∀ r, (waveRefine K U V r).rank ≤ k := by
  refine ⟨wave_compose U (fun r : J × L => V r.2 * K r.1) hu
    (wave_compose K V hc hv), fun r => ?_⟩
  unfold waveRefine
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (hk r.2.1))

end QuantumCommon
