import QuantumCommon.BandEvidence
import QuantumCommon.SpinThreshold

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n m r d b N R : ℕ} {p q c s t w G H A E α κ δ a D ε J : ℝ}
    {I : Type} [Fintype I]

def bandRow (n m : ℕ) (p t ε : ℝ) (N : ℕ) (A E G : ℝ) : Prop :=
  0 ≤ ε ∧ bandScale n m p t ε G N ≤ A^2 ∧
  bandCost n m p t ε (Fintype.card (Fin (m/2+1))) N ≤ E^2

theorem band_row (L : SpinPieces n m r) (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (U : Matrix (spinSpace n) (spinSpace n) ℂ)
    (W : Matrix (spinSpace m) (spinSpace m) ℂ)
    (u : I ↪ Fin (n/2+1)) (e : ∀ b, Fin d ↪ Fin (n-2*(u b).val+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (ht : ∀ b, targetProj W b = spinSeat m b * (spinSeat m b)ᴴ)
    (hw : ∀ b i, spinEnergy p n (u b).val + spinSlope p * ((e b i).val : ℝ) ≤ t)
    (he : spinNear (waveChannel (spinSpread L) (U * spinRecord p n * Uᴴ))
      (W * spinRecord p m * Wᴴ) ε)
    (hA : H^2 ≤ A^2) (hb : (Fintype.card I:ℝ) ≤ H^2) (h : bandRow n m p t ε N A E G) :
    bandBounds W (targetEnergy p m) (bandOut L (fun b =>
      wavePacket (energyCols (U * spinSeat n (u b)) (e b)))) bandLabel t N H A E G := by
  refine band_decay hW (band_law L U W u e hp hq hn hm hW ht hw he) ?_ hA h.1 h.2.1 h.2.2
  exact (band_total L _ hf (fun i => source_packet_unit U (u i) (e i) hU hd)).trans_le hb

theorem band_first (L : SpinPieces n m r) (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (u : I ↪ Fin (n/2+1)) (e : ∀ b, Fin d ↪ Fin (n-2*(u b).val+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hw : ∀ b i, spinEnergy p n (u b).val + spinSlope p * ((e b i).val : ℝ) ≤ t)
    (he : spinNear (waveChannel (spinSpread L) (blockDiagonal' (spinFirst p n)))
      (blockDiagonal' (spinFirst p m)) ε)
    (hA : H^2 ≤ A^2) (hb : (Fintype.card I:ℝ) ≤ H^2) (h : bandRow n m p t ε N A E G) :
    bandBounds 1 (targetEnergy p m) (bandOut L (fun b =>
      wavePacket (energyCols (spinSeat n (u b)) (e b)))) bandLabel t N H A E G := by
  rw [← spin_first_blocks, ← spin_first_blocks] at he
  simpa only [Matrix.one_mul] using
    band_row L hf 1 1 u e hp hq hn hm hd (by simp) (by simp) (target_one m) hw
      (by simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using he)
      hA hb h

theorem band_second (L : SpinPieces n m r) (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (u : I ↪ Fin (n/2+1)) (e : ∀ b, Fin d ↪ Fin (n-2*(u b).val+1))
    (hp : 0 < p) (hq : p < 1/2) (hu : c^2+s^2=1) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hw : ∀ b i, spinEnergy p n (u b).val + spinSlope p * ((e b i).val : ℝ) ≤ t)
    (he : spinNear (waveChannel (spinSpread L) (blockDiagonal' (spinRow p c s n)))
      (blockDiagonal' (spinRow p c s m)) ε)
    (hA : H^2 ≤ A^2) (hb : (Fintype.card I:ℝ) ≤ H^2) (h : bandRow n m p t ε N A E G) :
    bandBounds (spinTurn c s m) (targetEnergy p m) (bandOut L (fun b =>
      wavePacket (energyCols (spinFrame c s (spinSeat n (u b))) (e b)))) bandLabel t N H A E G := by
  rw [← spin_second_blocks, ← spin_second_blocks] at he
  simp only [source_seat_turn]
  exact band_row L hf _ _ u e hp hq hn hm hd (spin_turn_unit n hu)
    (spin_turn_unit m hu) (target_turn m hu) hw he hA hb h

end QuantumCommon
