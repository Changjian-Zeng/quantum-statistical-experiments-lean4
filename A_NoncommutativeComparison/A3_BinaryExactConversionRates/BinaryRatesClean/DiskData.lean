import ShiftAverage

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type}

open Polynomial
def vecAt (P : D → Polynomial ℂ) (z : ℂ) : D → ℂ := fun i => (P i).eval z

def diskEnergy (F : (D → ℂ) → ℝ) (P : D → Polynomial ℂ) : ℝ :=
  ∫ w : Unit → ℂ, F (vecAt P (w ())) ∂directions Unit

def DiskLaw (B F : (D → ℂ) → ℝ) : Prop :=
  (∀ P : D → Polynomial ℂ, B (vecAt P 0) ≤ diskEnergy F P) ∧
  ∀ x : D → ℂ, ∀ ε : ℝ, 0 < ε → ∃ Q : D → Polynomial ℂ,
    (∫ u : Unit → ℂ, F (x + u () • vecAt Q (u ())) ∂directions Unit) < B x + ε

def DiskMean (B : (D → ℂ) → ℝ) : Prop :=
  ∀ P : D → Polynomial ℂ, B (vecAt P 0) ≤ diskEnergy B P

theorem vec_cont (P : D → Polynomial ℂ) : Continuous (vecAt P) :=
  continuous_pi fun i => (P i).continuous

theorem shifted_vec (R : D → Polynomial ℂ) :
    ∃ Q : D → Polynomial ℂ, ∀ z : ℂ, vecAt R z = vecAt R 0 + z • vecAt Q z := by
  choose Q q using fun i => dvd_iff_isRoot.mpr
    (show IsRoot (R i - C ((R i).eval 0)) 0 by simp [IsRoot])
  refine ⟨Q, fun z => ?_⟩
  ext i
  have t := congrArg (eval z) (q i)
  simp only [eval_sub,eval_C,eval_mul,eval_X,sub_zero] at t
  exact sub_eq_iff_eq_add'.mp t

theorem disk_law_iff (B F : (D → ℂ) → ℝ) :
    DiskLaw B F ↔ ∀ x : D → ℂ, IsGLB {a | ∃ P, vecAt P 0 = x ∧ diskEnergy F P = a} (B x) := by
  constructor
  · rintro ⟨l,h⟩ x
    refine ⟨?_, fun r hr => le_of_forall_pos_le_add fun ε e => ?_⟩
    · rintro _ ⟨P,rfl,rfl⟩
      exact l P
    obtain ⟨Q,q⟩ := h x ε e
    let R := fun i => C (x i) + X * Q i
    have er (z : ℂ) : vecAt R z = x + z • vecAt Q z := by
      funext i
      simp [vecAt,R]
    have m : r ≤ diskEnergy F R := hr ⟨R,by simp [er],rfl⟩
    simp only [diskEnergy,er] at m
    exact m.trans q.le
  · intro t
    refine ⟨fun P => (t _).1 ⟨P,rfl,rfl⟩, fun x ε e => ?_⟩
    obtain ⟨_,⟨R,rfl,rfl⟩,a⟩ := (t x).exists_between (lt_add_of_pos_right (B x) e)
    obtain ⟨Q,q⟩ := shifted_vec R
    refine ⟨Q,?_⟩
    unfold diskEnergy at a
    exact (integral_congr_ae (Eventually.of_forall fun w : Unit → ℂ =>
      congrArg F (q (w ())).symm)).trans_lt a.2

end SphereCalculus
#print axioms SphereCalculus.vecAt
#print axioms SphereCalculus.diskEnergy
#print axioms SphereCalculus.DiskLaw
#print axioms SphereCalculus.DiskMean
#print axioms SphereCalculus.vec_cont
#print axioms SphereCalculus.shifted_vec
#print axioms SphereCalculus.disk_law_iff
