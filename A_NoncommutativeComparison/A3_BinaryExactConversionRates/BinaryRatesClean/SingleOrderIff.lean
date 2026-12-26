import RowCriterion

noncomputable section
namespace SlopeForms
open CongruentForms JointGrid

theorem single_rows_iff {L : Type} [Fintype L] [DecidableEq L] {b : L}
    {w : L → ℝ} {A : RowFamily L} {R : ℝ} {X Y : Packet L}
    (hb : w b < 0) (hw : ∀ l, l ≠ b → 0 < w l)
    (hp : ∀ i l, 0 ≤ A.p i l) (hs : ∀ i, ∑ l, A.p i l = 1) :
    SingleRows A b w R X Y ↔
      ∀ c, NegDegree b w c → ∀ i, A.p i = degreePart c →
        AtSlope R (A.M i) (∑ l, c l) X Y := by
  constructor
  · intro h c hc i eq
    obtain ⟨pos, _, _, val⟩ := single_frequency hc
    have t := h i (by rw [eq]; exact pos)
    rw [eq, singleOrder, ← val] at t
    exact t
  · intro h i hi
    obtain ⟨c, hc, eq, val⟩ := single_of_frequency hb hw (hp i) (hs i) hi
    rw [← val]
    exact h c hc i eq.symm

end SlopeForms
#print axioms SlopeForms.single_rows_iff
