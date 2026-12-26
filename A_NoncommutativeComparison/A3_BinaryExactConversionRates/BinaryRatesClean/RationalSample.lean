import RowSample

noncomputable section
namespace SlopeForms
open WindowBridge JointGrid SingleSign

def RationalRows {L : Type} (a : L → Fin 2) (s : L → ℝ) : Prop :=
  OpenPowers s ∧ (∀ i, ∃ q : ℚ, (q : ℝ) = s i) ∧
    Function.Injective (fun i => (a i, s i))

theorem rational_trim {k : ℕ} (hk : 2 ≤ k) (P : Slots k → Prop) :
    RationalRows (fun i : {l // P l} => i.val.1) (selected (powerAt k) P) := by
  refine ⟨selected_open (slots_open hk) P, ?_, ?_⟩
  · intro i
    change ∃ q : ℚ, (q : ℝ) = i.val.2.val
    rcases i.val.2.property with h | h
    · exact ((rational_grid hk).2 _ h).2.2
    · obtain ⟨q, e⟩ := ((rational_grid hk).2 _ h).2.2
      exact ⟨-q, by rw [Rat.cast_neg, e, neg_neg]⟩
  · intro i j e
    have a : (i.val.1, i.val.2.val) = (j.val.1, j.val.2.val) := e
    exact Subtype.ext (Prod.ext (Prod.mk.inj a).1 (Subtype.ext (Prod.mk.inj a).2))

end SlopeForms

#print axioms SlopeForms.RationalRows
#print axioms SlopeForms.rational_trim
