import TopLaw
import TopUnit
import CompatibleProduct

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid SingleSign QCert

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem compatible_top (m : Compatible M) : TopLaw (topValue M 1) where
  pos X nx := by
    rw [top_eigen X (m.pos X), Real.rpow_one]
    exact peak_pos (m.pos X).eigenvalues_pos
  one := top_unit m
  add X Y _ _ := top_sum m X Y
  mul X Y _ _ := top_product m X Y (compatible_product m X Y)
  scale X _ a h := top_scale m X a h

theorem full_positive (m : Compatible M) (X : Packet L) [Nonempty X.D] {q : ℝ}
    (hq : 0 < q) : 0 < traceValue M q X :=
  (trace_law hq m).pos X ‹Nonempty X.D›

end ExteriorPowers

#print axioms ExteriorPowers.compatible_top
#print axioms ExteriorPowers.full_positive
