import QuantumCommon.BandHelly

noncomputable section
namespace QuantumCommon
open Real

variable {m : ℕ} {p q x y t v g J γ W : ℝ}

def bandAtCenter (m : ℕ) (p q x y t v g J γ W : ℝ) (b : Fin (m/2+1)) (r : ℝ) : Prop :=
  bandTip m p q x y t v g b (J * sourceGaussian γ W r b)

theorem band_center_iff_pair (hJ : 0 ≤ J) (hγ : 0 ≤ γ) :
    (∃ r, ∀ b, bandAtCenter m p q x y t v g J γ W b r) ↔
    ∀ i j, ∃ r, bandAtCenter m p q x y t v g J γ W i r ∧
      bandAtCenter m p q x y t v g J γ W j r := by
  refine ⟨fun ⟨r,hr⟩ i j => ⟨r,hr i,hr j⟩,band_pair_center _ ?_⟩
  intro b u w z huw hwz hu hz
  rcases band_gaussian_between (W := W) b hγ huw hwz with h|h
  · exact band_tip_mono hu (mul_le_mul_of_nonneg_left h hJ)
  · exact band_tip_mono hz (mul_le_mul_of_nonneg_left h hJ)

def bandTipValue (m : ℕ) (p q x y t v g : ℝ) (b : Fin (m/2+1)) : ℝ :=
  let i := targetReach p m b t
  let k := targetReach q m b v
  if 0 ≤ i ∧ 0 ≤ k then
    (1+1/(2*g))*targetEstimate x y (m-2*b.val) ⌊i⌋₊ ⌊k⌋₊
  else 0

theorem band_tip_iff_value (hJ : 0 ≤ J) {b : Fin (m/2+1)} :
    bandTip m p q x y t v g b J ↔ bandTipValue m p q x y t v g b ≤ J := by
  unfold bandTipValue bandTip
  dsimp only
  split
  · next h => exact ⟨fun ht => ht h.1 h.2,fun ht _ _ => ht⟩
  · next h => exact ⟨fun _ => hJ,fun _ hi hk => (h ⟨hi,hk⟩).elim⟩

end QuantumCommon
