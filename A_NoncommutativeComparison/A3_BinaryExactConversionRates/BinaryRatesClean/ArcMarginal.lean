import ArcTests
import JointPhase

noncomputable section
namespace CircleRead
open TargetForms SlopeForms

variable {L : Type}

theorem join_steps {k j : PhaseLabel L} (hk : Steps k) (hj : Steps j) :
    Steps (joinLabel k j) := by
  rintro ⟨a, b⟩
  simp only [joinLabel, Prod.mk.injEq]
  exact (hk a).inter (hj b)

theorem left_slice (i : PhaseLabel (Pairs L)) (a : Option L) :
    {w | (i.pick w).1 = a} = ⋃ b, {w | i.pick w = (a, b)} := by
  ext w
  simp [Prod.ext_iff]

theorem right_slice (i : PhaseLabel (Pairs L)) (b : Option L) :
    {w | (i.pick w).2 = b} = ⋃ a, {w | i.pick w = (a, b)} := by
  ext w
  simp [Prod.ext_iff]

variable [Fintype L]

def leftLabel (i : PhaseLabel (Pairs L)) : PhaseLabel (Option L) where
  pick w := (i.pick w).1
  meas a := by
    rw [left_slice]
    exact MeasurableSet.iUnion fun b => i.meas (a, b)

def rightLabel (i : PhaseLabel (Pairs L)) : PhaseLabel (Option L) where
  pick w := (i.pick w).2
  meas b := by
    rw [right_slice]
    exact MeasurableSet.iUnion fun a => i.meas (a, b)

theorem left_steps {i : PhaseLabel (Pairs L)} (h : Steps i) : Steps (leftLabel i) := by
  intro a
  change Pieces {w | (i.pick w).1 = a}
  rw [left_slice]
  exact pieces_union fun b => h (a, b)

theorem right_steps {i : PhaseLabel (Pairs L)} (h : Steps i) : Steps (rightLabel i) := by
  intro b
  change Pieces {w | (i.pick w).2 = b}
  rw [right_slice]
  exact pieces_union fun a => h (a, b)

theorem join_marginals (i : PhaseLabel (Pairs L)) : joinLabel (leftLabel i) (rightLabel i) = i :=
  rfl

theorem marginal_sum (i : PhaseLabel (Pairs L)) (l : L) :
    pairMass (freq i) l = freq (leftLabel i) (some l) + freq (rightLabel i) (some l) :=
  congrArg₂ (· + ·) (freq_first (leftLabel i) (rightLabel i) (some l))
    (freq_second (leftLabel i) (rightLabel i) (some l))

theorem left_join (k j : PhaseLabel (Option L)) : leftLabel (joinLabel k j) = k := rfl

theorem right_join (k j : PhaseLabel (Option L)) : rightLabel (joinLabel k j) = j := rfl

end CircleRead
#print axioms CircleRead.join_steps
#print axioms CircleRead.left_slice
#print axioms CircleRead.right_slice
#print axioms CircleRead.leftLabel
#print axioms CircleRead.rightLabel
#print axioms CircleRead.left_steps
#print axioms CircleRead.right_steps
#print axioms CircleRead.join_marginals
#print axioms CircleRead.marginal_sum
#print axioms CircleRead.left_join
#print axioms CircleRead.right_join
