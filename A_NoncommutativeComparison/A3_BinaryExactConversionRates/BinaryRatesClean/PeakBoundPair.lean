import PeakModel

namespace PeakForms
open JointGrid
set_option maxHeartbeats 550000

variable {L : Type} {D : ℝ} {g : Packet L → ℝ}

theorem pair_transfer {I : Type*} {p : Packet L → ℝ} {f q : I → Packet L → ℝ}
    (hg : PeakModel D g p) (hf : ∀ i, PeakModel D (f i) (q i)) (h : PeakTest p q)
    (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D] {t : ℝ} (ht : 0 ≤ t)
    (test : ∀ i, f i X ≤ t * f i Y) :
    g X ≤ 2 * (Fintype.card X.D:ℝ) * (Fintype.card Y.D:ℝ) * (t * g Y) := by
  obtain ⟨i,hi⟩ := h X Y ‹_› ‹_›
  have a : q i X ≤ t * ((Fintype.card Y.D:ℝ) * q i Y) :=
    ((hf i).lower X).trans ((test i).trans (mul_le_mul_of_nonneg_left ((hf i).upper Y) ht))
  have b := mul_le_mul (hg.lower Y) a ((hf i).nonneg X) (hg.eval.pos Y ‹_›).le
  have e := hi.trans (mul_le_mul_of_nonneg_left b (by norm_num))
  apply (mul_le_mul_iff_left₀ ((hf i).pos Y)).mp
  calc
    _ ≤ ((Fintype.card X.D:ℝ) * p X) * q i Y :=
      mul_le_mul_of_nonneg_right (hg.upper X) ((hf i).nonneg Y)
    _ = (Fintype.card X.D:ℝ) * (p X * q i Y) := mul_assoc _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (Fintype.card X.D))).trans_eq (by ring)

end PeakForms
#print axioms PeakForms.pair_transfer