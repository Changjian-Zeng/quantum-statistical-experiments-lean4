import TopLaw

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid CongruentForms

variable {L : Type}

theorem ordinary_top [Fintype L] {v : L → ℝ} {g : Packet L → ℝ} (r : Ordinary v g) :
    TopLaw (symRadius v g) := by
  have nn (X : Packet L) : 0 ≤ symRadius v g X := (sym_maximum r X).1.1
  refine ⟨fun X => (radius_pos_iff r X).mpr, radius_unit r, ?_, ?_,
    fun X _ _ ha => radius_scale r ha X⟩
  · intro X Y hx hy
    apply (Real.rpow_left_inj (nn _) (le_max_of_le_left (nn X)) r.degree.ne').mp
    rw [Real.rpow_max (nn X) (nn Y) r.degree.le, peak_sum_law r]
  · intro X Y hx hy
    apply (Real.rpow_left_inj (nn _) (mul_nonneg (nn X) (nn Y)) r.degree.ne').mp
    rw [Real.mul_rpow (nn X) (nn Y), peak_tensor_law r]

end ExteriorPowers
#print axioms ExteriorPowers.ordinary_top
