import QuantumCommon.BandCost
import QuantumCommon.SourceFrame
import QuantumCommon.TargetTail

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {F I S : Type} [Fintype F] [DecidableEq F] [Fintype I] [Fintype S]

def bandLaw (W : Matrix F F ℂ) (X : F → ℝ) (u : I → F → ℂ) (π : I → S)
    (t : ℝ) (n m : ℕ) (p ε : ℝ) : Prop :=
  ∀ (g : S → ℝ) (l G : ℝ), (∀ j, g j ∈ Set.Icc (0:ℝ) 1) → ∑ j, g j ≤ G →
    ∑ i, g (π i) * waveNorm ((1-waveBelow W X (t+l)) *ᵥ u i)^2 ≤
      bandCost n m p t ε G l

variable {n m r d : ℕ} {p t ε : ℝ}

def bandLabel (i : I × SpinIndex n m r) := i.2.2.1

theorem band_law (L : SpinPieces n m r)
    (U : Matrix (spinSpace n) (spinSpace n) ℂ)
    (W : Matrix (spinSpace m) (spinSpace m) ℂ)
    (u : I ↪ Fin (n/2+1)) (e : ∀ b, Fin d ↪ Fin (n-2*(u b).val+1))
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hm : 0 < m)
    (hW : Wᴴ * W = 1)
    (ht : ∀ b, targetProj W b = spinSeat m b * (spinSeat m b)ᴴ)
    (hw : ∀ b i, spinEnergy p n (u b).val + spinSlope p * ((e b i).val : ℝ) ≤ t)
    (he : spinNear (waveChannel (spinSpread L) (U * spinRecord p n * Uᴴ))
      (W * spinRecord p m * Wᴴ) ε) :
    bandLaw W (targetEnergy p m) (bandOut L (fun b =>
      wavePacket (energyCols (U * spinSeat n (u b)) (e b)))) bandLabel t n m p ε := by
  intro g l G hg hgA
  obtain ⟨hh,hi⟩ := band_complement W (targetEnergy p m) hW (t+l)
  exact (band_observe (spinSpread L) (targetProj W) (fun j => j.2.1) g _
    (1-waveBelow W (targetEnergy p m) (t+l))
    (fun i => by rw [ht]; exact band_spread_label L i)
    (target_complete W hW) hg hh hi (by positivity)
    (source_frame_le U u e hp hq hn hw) he).trans
    (target_weighted_tail W hW g n hp hq hm (fun b => (hg b).1) hgA)

end QuantumCommon
