import QuantumCommon.EnergyReady
import QuantumCommon.SpinFrame
import QuantumCommon.SpinRows
import QuantumCommon.EnergyExact

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {F J B T : Type} [Fintype F] [DecidableEq F] [Fintype J] [Fintype B]

set_option maxHeartbeats 1800000 in
theorem spin_input {n : ℕ} (u : B → Fin (n/2+1))
    {l q₀ x y : ℝ} (hl : 0 < l) (hl' : l < 1/2)
    (hq : 0 < q₀) (hq' : q₀ < 1/2) (hu : x^2+y^2=1)
    (t L : T → ℝ) {z H w D p c : ℝ}
    (ht : ∀ q, z-H ≤ t q ∧ t q ≤ z) (hw : 1 ≤ w)
    (hk : spinSlope l ≤ D) (hk' : spinSlope q₀ ≤ D)
    (hc : 0 < c) (hL : ∀ q, 0 < L q) :
    let h := fun b => n-2*(u b).val
    let E := fun b => spinEnergy l n (u b).val
    let E' := fun b => spinEnergy q₀ n (u b).val
    let β := spinSlope l
    let β' := spinSlope q₀
    let G := spinSpace n
    let U := fun b => spinSeat n (u b)
    let V := fun b => spinFrame x y (U b)
    energyFits h E β w (z-H) z → energyFits h E' β' w p p →
    (∀ b q i j, energyZone h E β w D (t q) b i → energyZone h E' β' w D p b j →
      4*c*L q ≤ w * spinEntry x y (h b) i j) →
    ∃ e : ∀ b, T → (Fin ⌊w⌋₊ ↪ Fin (h b+1)),
    ∃ f : ∀ b, Fin ⌊w⌋₊ ↪ Fin (h b+1),
      (∀ b q i, energyZone h E β w D (t q) b (e b q i)) ∧
      (∀ b j, energyZone h E' β' w D p b (f b j)) ∧
      ∀ (K : B × J → Matrix F G ℂ) (r : ℝ)
        (W Z : B × J → Matrix F F ℂ) (X Y : B × J → F → ℝ) (a : ℝ) (R : ℕ),
        (∀ i, (W i)ᴴ * W i = 1) → (∀ i, (Z i)ᴴ * Z i = 1) → 0 ≤ a → a+R ≤ r →
        (∀ q i, let x := waveBand (W i) (X i) (t q-a) (t q+R) *ᵥ
                         (K i *ᵥ wavePacket (energyCols (U i.1) (e i.1 q)))
                let y := waveBelow (Z i) (Y i) (p+R) *ᵥ
                         (K i *ᵥ wavePacket (energyCols (V i.1) (f i.1)))
                waveReal x y ≤ L q * (waveNorm x * waveNorm y)) →
        (∀ q, waveEvidence W Z X Y
          (fun i => K i *ᵥ wavePacket (energyCols (U i.1) (e i.1 q)))
          (fun i => K i *ᵥ wavePacket (energyCols (V i.1) (f i.1)))
          (t q) p a R (L q * (c * Fintype.card B))) → waveExperiment K t r c := by
  intro h E E' β β' G U V hf hf' ha
  have hU : ∀ b, (U b)ᴴ * U b = 1 := fun b => spin_seat_unit n (u b)
  refine energy_experiment h E E' t L U V ht hw (spin_slope_pos hl hl')
    (spin_slope_pos hq hq') hk hk' hc hL hf hf' hU
    (fun b => spin_frame_unit _ (hU b) hu) ?_
  intro b q i j hi hj
  unfold V
  rw [spin_frame_gram _ (hU b)]
  exact ha b q i j hi hj

end QuantumCommon
