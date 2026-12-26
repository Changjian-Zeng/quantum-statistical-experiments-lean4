import JointPhase

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} 

theorem gap_nn (i j : PhaseLabel L) : 0 ≤ gapMass i j := measureReal_nonneg

theorem gap_comm (i j : PhaseLabel L) : gapMass i j = gapMass j i := by
  unfold gapMass
  congr 1
  exact Set.ext fun _ => ne_comm

theorem gap_triangle (i j k : PhaseLabel L) :
    gapMass i k ≤ gapMass i j + gapMass j k := by
  let _ := directions_prob Unit
  unfold gapMass
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro w h
  exact or_iff_not_imp_left.mpr fun z e => h ((not_not.mp z).trans e)

theorem freq_le_gap (i j : PhaseLabel L) (l : L) :
    freq i l ≤ freq j l + gapMass i j := by
  let _ := directions_prob Unit
  unfold freq gapMass
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro w h
  exact or_iff_not_imp_left.mpr fun z e => z (e.symm.trans h)

theorem freq_dist [Fintype L] (i j : PhaseLabel L) : dist (freq i) (freq j) ≤ gapMass i j := by
  apply (dist_pi_le_iff (gap_nn i j)).mpr
  intro l
  rw [Real.dist_eq,abs_le]
  have h := freq_le_gap j i l
  rw [gap_comm] at h
  constructor <;> linarith [freq_le_gap i j l]

end CircleRead
#print axioms CircleRead.gap_nn
#print axioms CircleRead.gap_comm
#print axioms CircleRead.gap_triangle
#print axioms CircleRead.freq_le_gap
#print axioms CircleRead.freq_dist
