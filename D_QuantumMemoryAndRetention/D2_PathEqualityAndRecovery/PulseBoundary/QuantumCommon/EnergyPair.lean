import QuantumCommon.EnergyWindow

/-! A moving family on the left and a fixed family on the right. -/
namespace QuantumCommon

theorem energy_pair {B T : Type} (h : B → ℕ) (E E' : B → ℝ) (t : T → ℝ)
    {z H w β β' K p : ℝ} (ht : ∀ q, z-H ≤ t q ∧ t q ≤ z)
    (hw : 1 ≤ w) (hb : 0 < β) (hb' : 0 < β') (hk : β ≤ K) (hk' : β' ≤ K)
    (hl : ∀ b, E b + β * (⌊w⌋₊ : ℝ) ≤ z-H)
    (hu : ∀ b, z < E b + β * ((h b : ℝ) + 1))
    (hl' : ∀ b, E' b + β' * (⌊w⌋₊ : ℝ) ≤ p)
    (hu' : ∀ b, p < E' b + β' * ((h b : ℝ) + 1)) :
    ∃ U : ∀ b, T → (Fin ⌊w⌋₊ ↪ Fin (h b+1)),
    ∃ V : ∀ b, Fin ⌊w⌋₊ ↪ Fin (h b+1),
      (∀ b q i, E b + β * ((U b q i).val : ℝ) ∈ Set.Icc (t q - K*w) (t q)) ∧
      ∀ b j, E' b + β' * ((V b j).val : ℝ) ∈ Set.Icc (p - K*w) p := by
  refine ⟨fun b q => energyPick hb ((hl b).trans (ht q).1) ((ht q).2.trans_lt (hu b)),
    fun b => energyPick hb' (hl' b) (hu' b), fun b q => ?_, fun b => ?_⟩
  · exact energy_window hw hb hk ((hl b).trans (ht q).1) ((ht q).2.trans_lt (hu b))
  · exact energy_window hw hb' hk' (hl' b) (hu' b)

end QuantumCommon
