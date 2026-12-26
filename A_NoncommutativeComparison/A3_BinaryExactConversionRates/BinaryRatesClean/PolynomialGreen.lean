import LeviComm
import SphereWordSymbol

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [Nonempty D] [DecidableEq D] {m : ℕ} {P f : Poly D}

theorem polynomial_green (p : conjPoly P = P) (c : Curvature P) (h : Order m f)
    (t : ℝ) (j : (Fin m → D) → ℂ) :
    GreenFields (realWeight P) m t (column (grad f)) (field (sphereLap (exponent P m t) f))
      (wordEval m j) (rows f) (levi P) (column (grad (sphereLap (exponent P m t) f)))
        (column (rowDiv (exponent P m t) f)) := by
  refine ⟨fun z hz => row_zero f hz,?_,c,fun z hz => comm_field h P t hz,?_,
    lap_norm p m t f,row_norm p m t f,row_int (real_of_conj p) m t f⟩
  · intro z hz
    refine ⟨fun i j => ?_,fun i => row_derivative f i hz⟩
    change ev z (tang i (tang j f)) - ev z (tang j (tang i f)) = _
    rw [← map_sub, tang_comm,map_sub,map_mul,map_mul,ev_X,ev_X]
    rfl
  · have e : field (wordPoly m j) = wordEval m j := by
      ext z : 1
      exact word_ev m j z
    have a : ⇑(column (grad (wordPoly m j))) = fun _ => 0 := by
      funext z i
      change ev z (tang i (wordPoly m j)) = 0
      rw [word_tang,map_zero]
    rw [← e,sphereLap,div_parts p,a]

end SphereCalculus
#print axioms SphereCalculus.polynomial_green
