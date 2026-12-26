import QuantumCommon.Joint
import QuantumCommon.FcOneBlocks

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I O F D E H τ : Type}

theorem jdGram_join [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype E] [Fintype H]
    (A : Matrix I D ℂ) (T : τ → Matrix D D ℂ)
    (L : E → Matrix O D ℂ) (M : H → Matrix F D ℂ)
    (hg : (∑ e, (L e)ᴴ * L e) + (∑ b, (M b)ᴴ * M b) = Aᴴ * A) :
    Exact (fun i => A * T i * Aᴴ)
      (fun i => fromBlocks (∑ e, L e * T i * (L e)ᴴ) 0 0 (∑ b, M b * T i * (M b)ᴴ)) := by
  let U : E ⊕ H → Matrix (O ⊕ F) D ℂ :=
    Sum.elim (fun e => fromRows (L e) 0) (fun b => fromRows 0 (M b))
  let f := (Fintype.equivFin (E ⊕ H)).symm
  apply (unrestricted_iff _ _).mpr
  apply (gram_family_iff _ Fintype.card_pos _ _ _).mpr
  refine ⟨_, fun t => U (f t), fun _ => rank_le_card_height _, ?_, fun i => ?_⟩
  · rw [Fintype.sum_equiv f _ (fun x => (U x)ᴴ * U x) (fun _ => rfl)]
    simpa [Fintype.sum_sum_type, U, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows] using hg
  · rw [Fintype.sum_equiv f _ (fun x => U x * T i * (U x)ᴴ) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, U, Sum.elim_inl, Sum.elim_inr, fromRows_mul,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_zero, Matrix.zero_mul]
    ext (x|x) (y|y) : 1 <;> simp [Matrix.sum_apply]

end QuantumCommon
