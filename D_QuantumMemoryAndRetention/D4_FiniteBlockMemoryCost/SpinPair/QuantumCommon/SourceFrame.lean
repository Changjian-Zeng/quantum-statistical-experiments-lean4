import QuantumCommon.SourcePacket
import QuantumCommon.WaveChannel

/-! Joint domination for a family with distinct source blocks. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {n r : ℕ} {p T : ℝ} {B : Type} [Fintype B]
    (W : Matrix (spinSpace n) (spinSpace n) ℂ)

theorem source_blocks_sum (p : ℝ) :
    ∑ b : Fin (n/2+1), spinBlock p n b.val (W * spinSeat n b) =
      W * spinRecord p n * Wᴴ := by
  rw [spin_first_blocks, ← spin_seat_blocks, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [spinFirst, spinBlock, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

variable (u : B ↪ Fin (n/2+1))

theorem source_blocks_le (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∑ b, spinBlock p n (u b).val (W * spinSeat n (u b)) ≤
      W * spinRecord p n * Wᴴ := by
  classical
  let f := fun b : Fin (n/2+1) => spinBlock p n b.val (W * spinSeat n b)
  have hs : ∑ b, f (u b) = ∑ b ∈ Finset.univ.image u, f b :=
    (Finset.sum_image u.injective.injOn).symm
  rw [← source_blocks_sum]
  exact le_trans (le_of_eq hs) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun b _ _ => (spin_block_psd p n b.val _ hp hq (by omega)).nonneg)

set_option maxHeartbeats 800000 in
theorem source_frame_le (e : ∀ b, Fin r ↪ Fin (n-2*(u b).val+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (hw : ∀ b i, spinEnergy p n (u b).val + spinSlope p * ((e b i).val : ℝ) ≤ T) :
    waveFrame (fun b => wavePacket (energyCols (W * spinSeat n (u b)) (e b))) ≤
      ((Real.sqrt n * Real.exp T : ℝ) : ℂ) • (W * spinRecord p n * Wᴴ) := by
  unfold waveFrame
  refine le_trans (Finset.sum_le_sum fun b _ =>
    source_packet_block (b := u b) (W * spinSeat n (u b)) (e b) hp hq hn (hw b)) ?_
  rw [← Finset.smul_sum, ← sub_nonneg, ← smul_sub]
  exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
    (source_blocks_le W u hp.le (by linarith : p ≤ 1)))).smul
      (show (0 : ℂ) ≤ ((Real.sqrt n * Real.exp T : ℝ) : ℂ) by
        exact_mod_cast (by positivity : 0 ≤ Real.sqrt n * Real.exp T))).nonneg

end QuantumCommon
