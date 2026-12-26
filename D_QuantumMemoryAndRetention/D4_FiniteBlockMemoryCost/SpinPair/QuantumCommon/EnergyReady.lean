import QuantumCommon.WavePacketTest
import QuantumCommon.EnergyChoice

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {F G T J B : Type} [Fintype F] [DecidableEq F]
  [Fintype G] [Fintype J] [Fintype B]

set_option maxHeartbeats 1200000 in
theorem energy_experiment (h : B → ℕ) (E E' : B → ℝ) (t L : T → ℝ)
    (U V : ∀ b, Matrix G (Fin (h b+1)) ℂ)
    {z H w β β' D p c : ℝ}
    (ht : ∀ q, z-H ≤ t q ∧ t q ≤ z) (hw : 1 ≤ w)
    (hb : 0 < β) (hb' : 0 < β') (hk : β ≤ D) (hk' : β' ≤ D)
    (hc : 0 < c) (hL : ∀ q, 0 < L q)
    (hf : energyFits h E β w (z-H) z) (hf' : energyFits h E' β' w p p)
    (hu : ∀ b, (U b)ᴴ * U b = 1) (hv : ∀ b, (V b)ᴴ * V b = 1)
    (hx : energyAngle h E E' β β' w D p t L c U V) :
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
  obtain ⟨e,f,he,hf,hg⟩ := energy_choice h E E' t L U V ht hw hb hb' hk hk' hc hL hf hf' hx
  refine ⟨e,f,he,hf,?_⟩
  intro K r W Z X Y a R hW hZ ha hr hang hl
  let _ : NeZero ⌊w⌋₊ := ⟨(energy_count hw).1.ne'⟩
  exact wave_packet_experiment K t W Z X Y a R p (fun q b => energyCols (U b) (e b q))
    (fun b => energyCols (V b) (f b)) L hW hZ ha hr hL
    (fun _ b => energy_isometry _ _ (hu b)) (fun b => energy_isometry _ _ (hv b)) hang hg hl

end QuantumCommon
