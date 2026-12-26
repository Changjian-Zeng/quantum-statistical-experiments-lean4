import RayBase
import MatrixValues

noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms PeakForms ExteriorPowers Matrix QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {L : Type}

def slot (i : L) (X : Packet L) : Sq X.D := X.val i

theorem slot_compatible (i : L) : Compatible (slot i) where
  pos X := X.hp i
  add _ _ := rfl
  unitary _ _ _ _ _ h := h i
  scale _ _ _ := rfl
  tensor _ _ := rfl

variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem constant_trace (h : Ordinary c g) (i : L) (X : Packet L)
    (eq : ∀ j, X.val j = X.val i) :
    g X = traceValue (slot i) (∑ j, c j) X := by
  let U : Sq X.D := (X.hp i).1.eigenvectorUnitary
  let a := (X.hp i).1.eigenvalues
  have ha (k : X.D) : 0 < a k := (X.hp i).eigenvalues_pos k
  have l : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have r : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have spec : X.val i = U * diagonal (fun k => (a k : ℂ)) * Uᴴ := (X.hp i).1.spectral_theorem
  have e (j : L) : Uᴴ * X.val j * U = diagonal (fun k => (Real.exp (Real.log (a k)) : ℂ)) := by
    rw [eq j,spec,← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.one_mul,
      Matrix.mul_assoc,l,Matrix.mul_one]
    simp only [Real.exp_log (ha _)]
  rw [ordinary_diagonal h X U l r (fun k _ => Real.log (a k)) e,
    trace_eigen (M := slot i) X (X.hp i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  exact (Real.rpow_def_of_pos (ha k) _).symm

end RayForms
#print axioms RayForms.slot
#print axioms RayForms.slot_compatible
#print axioms RayForms.constant_trace
