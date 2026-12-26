import MomentConclusion
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section
namespace SphereCalculus
open SphereMoments CircleLimits

abbrev Poly (D : Type) := MvPolynomial (D ⊕ D) ℂ

variable {D : Type}

def ev (z : D → ℂ) : Poly D →+* ℂ :=
  MvPolynomial.eval (Sum.elim z (star z))

def dz (i : D) (f : Poly D) : Poly D := MvPolynomial.pderiv (Sum.inl i) f

def db (i : D) (f : Poly D) : Poly D := MvPolynomial.pderiv (Sum.inr i) f

theorem ev_continuous (f : Poly D) : Continuous (fun z => ev z f) := by
  have h : Continuous (fun z : D → ℂ => Sum.elim z (star z)) := by
    apply continuous_pi
    rintro (i | i)
    · exact continuous_apply i
    · exact (continuous_apply i).star
  exact (MvPolynomial.continuous_eval f).comp h

theorem dz_db (i j : D) (f : Poly D) : dz i (db j f) = db j (dz i f) :=
  MvPolynomial.pderiv_comm (Sum.inl i) (Sum.inr j) f

theorem db_db (i j : D) (f : Poly D) : db i (db j f) = db j (db i f) :=
  MvPolynomial.pderiv_comm (Sum.inr i) (Sum.inr j) f

end SphereCalculus

#print axioms SphereCalculus.Poly
#print axioms SphereCalculus.ev
#print axioms SphereCalculus.dz
#print axioms SphereCalculus.db
#print axioms SphereCalculus.ev_continuous
#print axioms SphereCalculus.dz_db
#print axioms SphereCalculus.db_db
