import PolynomialPair
import BiGrade
import SymSpace
import OrderSpace
import LapGradient

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [DecidableEq D]
variable {m n : ℕ} {P : Poly D}

abbrev TestSpace (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :=
  ↥(orderSpace D m) × ↥(symSpace D m)

def plainTest (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :
    TestSpace D m →ₗ[ℝ] FieldSpace D :=
  ((lapMap 0).comp (orderSpace D m).subtype).coprod (symEval D m)

def weightTest (P : Poly D) (m : ℕ) : TestSpace D m →ₗ[ℝ] FieldSpace D :=
  ((lapMap (exponent P m 1) - lapMap 0).comp (orderSpace D m).subtype).coprod 0

theorem test_cancel (P : Poly D) (m : ℕ) (t : ℝ) (z : TestSpace D m) :
    (plainTest D m + t • weightTest P m) z - wordEval m z.2.val =
      lapMap (exponent P m t) z.1.val := by
  rw [lap_affine]
  change lapMap 0 z.1.val + wordEval m z.2.val +
    t • ((lapMap (exponent P m 1) z.1.val - lapMap 0 z.1.val) + 0) - _ = _
  rw [add_zero, add_right_comm,add_sub_cancel_right]

theorem test_base (j : (Fin m → D) → ℂ) (h : symmetricWord D m j) :
    ∃ z, Vanishes (wordEval m j - plainTest D m z) := by
  refine ⟨(0,⟨j,h⟩),?_⟩
  change Vanishes (wordEval m j - (lapMap (0 : Poly D) 0 + wordEval m j))
  rw [map_zero,zero_add,sub_self]
  exact fun _ _ => rfl

theorem test_lower [Nonempty D] {f : Poly D} (h : BiOrder ((n+1)+m) (n+1) f)
    (x : D → ℂ) {g : FieldSpace D} (e : ∀ z, star z ⬝ᵥ z = 1 → ev z f = g z) :
    lowerOn x m (plainTest D m) n g := by
  refine ⟨(⟨f,bi_charge h⟩,0),_,flat_grade x h, ?_⟩
  have q : plainTest D m (⟨f,bi_charge h⟩,0) = field (sphereLap 0 f) := by
    change lapMap 0 f + symEval D m 0 = _
    rw [map_zero,add_zero]
    rfl
  rw [q]
  intro z u
  change (((n:ℝ)+1)*((m:ℝ)+n+Fintype.card D)) • g z -
    ev z (sphereLap 0 f) - ev z (flatLap f) = 0
  rw [← e z u,sphere_lower h u,← Complex.coe_smul,smul_eq_mul, Nat.cast_sub Fintype.card_pos]
  push_cast
  ring

end SphereCalculus
#print axioms SphereCalculus.TestSpace
#print axioms SphereCalculus.plainTest
#print axioms SphereCalculus.weightTest
#print axioms SphereCalculus.test_cancel
#print axioms SphereCalculus.test_base
#print axioms SphereCalculus.test_lower
