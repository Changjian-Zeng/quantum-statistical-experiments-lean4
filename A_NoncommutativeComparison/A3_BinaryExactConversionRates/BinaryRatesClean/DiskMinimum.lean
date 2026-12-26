import DiskSubstitution
import ShiftFamily

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type}

open Polynomial
variable {B F : (D → ℂ) → ℝ}

def innerAverage (F : (D → ℂ) → ℝ) (P Q : D → Polynomial ℂ) (w : Unit → ℂ) : ℝ :=
  ∫ u : Unit → ℂ, F (vecAt P (w ()) + u () • vecAt Q (u ())) ∂directions Unit

theorem inner_cont (c : Continuous F) (P Q : D → Polynomial ℂ) :
    Continuous (innerAverage F P Q) := by
  unfold innerAverage
  apply continuous_avg
  unfold Function.uncurry
  have e := vec_cont P
  have d := vec_cont Q
  fun_prop

theorem disk_minimum {I : Type} [Fintype I] [Nonempty I]
    (c : Continuous F) (a : DiskLaw B F) (P : D → Polynomial ℂ) (Q : I → D → Polynomial ℂ) :
    B (vecAt P 0) ≤ ∫ w, Finset.univ.inf' Finset.univ_nonempty
      (fun i : I => innerAverage F P (Q i) w) ∂directions Unit := by
  classical
  let H (w : Unit → ℂ) (r : I → ℂ) := F (vecAt P (w ()) + ∑ i, r i • vecAt (Q i) (r i))
  have ch : Continuous (Function.uncurry H) := by
    unfold H Function.uncurry
    have e := vec_cont P
    have d (i) := vec_cont (Q i)
    fun_prop
  have l (R : I → Polynomial ℂ) (h : ∀ i, (R i).eval 0 = 0) (u : Unit → ℂ) :
      B (vecAt P 0) ≤ ∫ w : Unit → ℂ, H w (fun i => (R i).eval (w ()) * u ()) ∂directions Unit := by
    obtain ⟨T,t,g⟩ := disk_substitution P Q R h u
    have k := a.1 T
    simp only [t,diskEnergy,g] at k
    exact k
  have r (w u : Unit → ℂ) (i : I) : H w (fun j => if j = i then u () else 0) =
      F (vecAt P (w ()) + u () • vecAt (Q i) (u ())) := by
    unfold H
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp
  have m := shift_minimum H ch _ l
  simp_rw [r] at m
  exact m

end SphereCalculus
#print axioms SphereCalculus.innerAverage
#print axioms SphereCalculus.inner_cont
#print axioms SphereCalculus.disk_minimum
