import QuantumCommon.SpinRows
import QuantumCommon.SpinFrame
import QuantumCommon.EnergyColumns
import QuantumCommon.EnergyExact
import QuantumCommon.WavePacketBound

/-! Selected spectral columns in an embedded spin block. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

theorem source_seat_turn (c s : ℝ) (n : ℕ) (b : Fin (n/2+1)) :
    spinFrame c s (spinSeat n b) = spinTurn c s n * spinSeat n b :=
  (spin_seat_action n (fun a => spinMatrix c s (n-2*a.val)) b).symm

variable {n r : ℕ} {p T : ℝ}

theorem source_seat_unit (W : Matrix (spinSpace n) (spinSpace n) ℂ) (b : Fin (n/2+1))
    (hW : Wᴴ * W = 1) :
    (W * spinSeat n b)ᴴ * (W * spinSeat n b) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW,
    Matrix.one_mul, spin_seat_unit]

theorem source_packet_unit (W : Matrix (spinSpace n) (spinSpace n) ℂ) (b : Fin (n/2+1))
    (e : Fin r ↪ Fin (n-2*b.val+1)) (hW : Wᴴ * W = 1) (hr : 0 < r) :
    waveNorm (wavePacket (energyCols (W * spinSeat n b) e)) = 1 := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact wave_packet_unit _ (energy_isometry _ e (source_seat_unit W b hW))

theorem source_packet_block {G : Type} {b : Fin (n/2+1)}
    (U : Matrix G (Fin (n-2*b.val+1)) ℂ) (e : Fin r ↪ Fin (n-2*b.val+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (hw : ∀ i, spinEnergy p n b.val + spinSlope p * ((e i).val : ℝ) ≤ T) :
    vecMulVec (wavePacket (energyCols U e)) (star (wavePacket (energyCols U e))) ≤
      ((Real.sqrt n * Real.exp T : ℝ) : ℂ) • spinBlock p n b.val U := by
  have hb : 2*b.val ≤ n := by omega
  exact wave_packet_spectral _ _ (fun i => spinWeight p n b.val (e i).val)
    (by positivity) (fun i => spin_exact_scale hp hq hn hb (Nat.le_of_lt_succ (e i).isLt)
      (hw i)) (energy_part U (fun i => spinWeight p n b.val i.val) e
        (fun i => (spin_weight_pos hp hq hb (Nat.le_of_lt_succ i.isLt)).le))

end QuantumCommon
