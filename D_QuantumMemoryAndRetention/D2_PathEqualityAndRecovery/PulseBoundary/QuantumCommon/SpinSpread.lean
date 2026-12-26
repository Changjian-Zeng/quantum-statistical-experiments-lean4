import QuantumCommon.WaveChannel
import QuantumCommon.WaveResolved
import QuantumCommon.SpinFinite
import QuantumCommon.WaveSignal
import QuantumCommon.WaveExperiment
import QuantumCommon.WaveCapacity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


abbrev SpinIndex (n m r : ℕ) := Fin (n/2+1) × Fin (m/2+1) × Fin r

variable {n m k r : ℕ} (L : SpinPieces n m r)

def spinSpread (i : SpinIndex n m r) :=
  spinSeat m i.2.1 * L i.1 i.2.1 i.2.2 * (spinSeat n i.1)ᴴ

theorem spin_slots (n m : ℕ) :
    Fintype.card (SpinIndex n m (spinCap n m)) = (n/2+1)*((m/2+1)*(2*(n+1)^2*(m+1)^2+1)) := by
  unfold SpinIndex
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem spin_spread_rank (hr : ∀ b t j, (L b t j).rank ≤ k)
    (i : SpinIndex n m r) : (spinSpread L i).rank ≤ k :=
  (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (hr i.1 i.2.1 i.2.2))

theorem spin_spread_full (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1) :
    ∑ i, (spinSpread L i)ᴴ * spinSpread L i = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (spin_seat_full n)
  calc
    _ = spinSeat n b * (∑ t, ∑ j, (L b t j)ᴴ * L b t j) * (spinSeat n b)ᴴ := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [spinSpread, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (spinSeat m t)ᴴ, spin_seat_unit, Matrix.one_mul]
    _ = _ := by rw [hf, Matrix.mul_one]

theorem spin_spread_apply (D : SpinBlocks n) :
    waveChannel (spinSpread L) (blockDiagonal' D) =
      blockDiagonal' (spinProcess L D) := by
  rw [waveChannel, ← spin_seat_blocks m, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [spinProcess, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [spinSpread, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockDiagonal' D), spin_seat_action, Matrix.mul_assoc,
    ← Matrix.mul_assoc (spinSeat n b)ᴴ, spin_seat_unit, Matrix.one_mul]

end QuantumCommon
