import EnergyResidual
import PairCircle

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits ExteriorPowers SphereCalculus SphereMoments MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L]

theorem gap_center (k : PhaseLabel L) (W : Packet L) (P Q : W.D → Polynomial ℂ) :
    0 ≤ labelEnergy W 0 k.pick P + labelEnergy (twin W) 0 k.pick Q -
      2 * (vecAt Q 0 ⬝ᵥ vecAt P 0).re := by
  have fi := label_int W 0 k.pick k.meas P
  have gi := label_int (twin W) 0 k.pick k.meas Q
  apply sub_nonneg.mpr
  rw [← pair_center Q P, ← integral_const_mul]
  refine (integral_mono ((integrable_pair Q P).const_mul (2 : ℝ)) (fi.add gi) ?_).trans_eq
    (integral_add fi gi)
  intro w
  change 2 * (vecAt Q (w ()) ⬝ᵥ vecAt P (w ())).re ≤
    Real.exp 0 * inverseForm (W.val (k.pick w)) (vecAt P (w ())) +
      Real.exp 0 * inverseForm ((twin W).val (k.pick w)) (vecAt Q (w ()))
  have b := energy_tangent (W.hp (k.pick w)) (vecAt P (w ())) (star (vecAt Q (w ())))
  rw [Real.exp_zero, one_mul, one_mul]
  have eq := twin_form W (k.pick w) (vecAt Q (w ()))
  rw [star_star] at b eq
  exact (sub_le_iff_le_add.mp b).trans_eq (congrArg (_ + ·) eq.symm)

theorem gap_low (k : PhaseLabel L) (W : Packet L) (x y : W.D → ℂ) :
    0 ≤ low k W x + low k (twin W) y - 2 * (y ⬝ᵥ x).re := by
  apply sub_nonneg.mpr
  apply sub_le_iff_le_add.mp
  apply (low_glb k W x).2
  rintro _ ⟨P, hp, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  apply sub_le_iff_le_add.mp
  apply (low_glb k (twin W) y).2
  rintro _ ⟨Q, hq, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  have e := sub_nonneg.mp (gap_center k W P Q)
  rw [hp] at e
  exact (congrArg (fun v : W.D → ℂ => 2 * (v ⬝ᵥ x).re) hq.symm).trans_le e

end CircleRead

#print axioms CircleRead.gap_center
#print axioms CircleRead.gap_low
