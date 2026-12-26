import QuantumCommon.SpinSpread

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {n m r : ℕ}

theorem spin_spread_near (L : SpinPieces n m r) (D : SpinBlocks n) (E : SpinBlocks m)
    (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (hd : IsQuantumState (blockDiagonal' D)) (he : IsQuantumState (blockDiagonal' E))
    {ε : ℝ} (hc : spinCover (spinProcess L D) E ε) :
    spinNear (waveChannel (spinSpread L) (blockDiagonal' D)) (blockDiagonal' E) ε := by
  have hp : (waveChannel (spinSpread L) (blockDiagonal' D)).PosSemidef := by
    apply Matrix.posSemidef_sum
    exact fun i _ => hd.1.mul_mul_conjTranspose_same _
  have ht : (waveChannel (spinSpread L) (blockDiagonal' D)).trace = 1 := by
    calc
      _ = ((∑ i, (spinSpread L i)ᴴ * spinSpread L i) * blockDiagonal' D).trace := by
        rw [waveChannel, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
      _ = 1 := by rw [spin_spread_full L hf, Matrix.one_mul,hd.2]
  rw [spin_spread_apply] at hp ht ⊢
  exact (spin_near_blocks (spinProcess L D) E (hp.isHermitian.sub he.1.isHermitian)
    (by rw [ht,he.2])).mpr hc

end QuantumCommon
