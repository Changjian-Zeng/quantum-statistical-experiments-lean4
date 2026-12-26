import SharedProjection

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  {A B : Mat H} {d n : ℕ} {P Q : Mat (Fin d)}

def CoversIntersections (F : WordFold d n) : Prop :=
  ∀ (J : Type) [Fintype J] [LinearOrder J] (X : J → Mat (Fin d))
    (hx : ∀ i, IsQuantumState (X i)) (w : J → ℝ) (t : ℝ) (i j : J),
    Commute (X i) (X j) →
    let Y := foldedRows F X
    let T := retainedProjector (folded_states F hx) w t
    let R := T i * T j
    Commute (Y i) (Y j) ∧ Commute (T i) (T j) ∧
      R.IsHermitian ∧ R*R = R ∧ R.PosSemidef ∧ R ≤ T i ∧ R ≤ T j ∧
      LinearMap.range R.mulVecLin =
        LinearMap.range (T i).mulVecLin ⊓ LinearMap.range (T j).mulVecLin ∧
      Commute R (Y i) ∧ Commute R (Y j)

theorem folded_intersections {F : WordFold d n} (hf : FoldCommutes F) :
    CoversIntersections F := by
  intro J _ _ X hx w t i j h
  have h' : Commute (foldedRows F X i) (foldedRows F X j) :=
    hf (X i) (X j) (hx i).1 (hx j).1 h
  exact ⟨h',coupled_projection (folded_states F hx) w t h'⟩

theorem folded_commutation (hd : 0 < d) (n : ℕ) :
    ∃ F : WordFold d n, HasMoment F ∧ HasSquare F ∧ FoldMoments F ∧
      FoldCommutes F ∧ CoversIntersections F ∧
      (0 < n → ∀ P Q : Mat (Fin d), P.PosSemidef → Q.PosSemidef →
        (Commute (F.forward.apply (tensorPowerMat P n))
          (F.forward.apply (tensorPowerMat Q n)) ↔ Commute P Q)) := by
  obtain ⟨F,ha,hb,hm,hc⟩ := folded_commuting_exists hd n
  exact ⟨F,ha,hb,hm,hc,folded_intersections hc,fun hn _ _ hp hq =>
    fold_commute_iff hm hn hp hq⟩

end MultipleDecisions
