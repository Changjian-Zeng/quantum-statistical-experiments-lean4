import QuantumCommon.BandOverlap

noncomputable section
namespace QuantumCommon
open Real

def bandTipTests (m : ℕ) (p q x y t v d J δ κ α γ W g : ℝ) (R N : ℕ) : Prop :=
  (∀ b, bandTipValue m p q x y (t+R) (v+R) g b ≤ J) ∧
  (∀ b, bandTipValue m p q x y (t-d) (v+R) g b ≤ δ) ∧
    ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j →
      bandOverlap (bandTipValue m p q x y (t+l) (v+j) g)
        (κ * exp (α*((l:ℝ)+j))) γ W

theorem band_tips_iff_tests {m N R : ℕ} {p q x y t v d J δ κ α γ W g : ℝ}
    (hJ : 0 ≤ J) (hδ : 0 ≤ δ) (hκ : 0 < κ) (hγ : 0 < γ) (hW : W ≠ 0) :
    bandTips m p q x y t v d J δ κ α γ W g R N ↔
    bandTipTests m p q x y t v d J δ κ α γ W g R N := by
  unfold bandTips bandTipTests
  refine and_congr (forall_congr' fun _ => band_tip_iff_value hJ)
    (and_congr (forall_congr' fun _ => band_tip_iff_value hδ) ?_)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
      band_center_iff_overlap (mul_pos hκ (Real.exp_pos _)) hγ hW

end QuantumCommon
