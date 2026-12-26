import RowCriterion

noncomputable section
namespace SlopeForms
open JointGrid CongruentForms TargetForms

variable {L : Type} [Fintype L] [Nonempty L]

theorem pair_order_iff {w : L → ℝ} (hw : ∀ l, 0 < w l)
    (A : RowFamily (Pairs L)) (hp : ∀ i k, 0 ≤ A.p i k) (hs : ∀ i, ∑ k, A.p i k = 1)
    (R : ℝ) (X Y : Packet L) :
    JointRows A w R X Y ↔
      ∀ c, PosDegree w c → ∀ j : JointIndex c, ∀ i, A.p i = j.w →
        AtSlope R (TargetForms.overlap (A.N i) (A.M i)) ((∑ l, c l) / (2 * j.θ)) X Y := by
  constructor
  · intro h c hc j i e
    obtain ⟨b,o⟩ := pair_order hc j
    rw [← o,← e]
    exact h i (e.symm ▸ b)
  · intro h i b
    obtain ⟨c,hc,j,e⟩ := pair_index hw (hp i) (hs i) b
    rw [← e,(pair_order hc j).2]
    exact h c hc j i e.symm

end SlopeForms
#print axioms SlopeForms.pair_order_iff