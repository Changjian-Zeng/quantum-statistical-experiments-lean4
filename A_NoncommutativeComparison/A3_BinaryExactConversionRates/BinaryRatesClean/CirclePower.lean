import ReadMatrix

noncomputable section
namespace CircleRead
open MeasureTheory SphereCalculus SphereMoments

theorem circle_power {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun w : Unit → ℂ => w ^ n) (directions Unit) (directions Unit) := by
  let _ := directions_prob Unit
  have c : Continuous (fun w : Unit → ℂ => w ^ n) := by fun_prop
  refine ⟨c.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  rw [integral_map c.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have d := shift_average (fun _ w => f w) (f.continuous.comp continuous_snd) n
  simp only [integral_const,probReal_univ,one_smul] at d
  refine Eq.trans ?_ d
  have r (u : Unit → ℂ) (h : star u ⬝ᵥ u = 1) :
      (∫ w : Unit → ℂ, f ((w () ^ n) • u) ∂directions Unit) =
      ∫ w : Unit → ℂ, f (w ^ n) ∂directions Unit := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u ()) hn
    have ez : ‖z‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
      rw [← norm_pow, hz, shift_unit_norm h, one_pow]
    refine Eq.trans (integral_congr_ae (.of_forall fun w => ?_))
      (phase_real ez (f.continuous.comp c))
    change f ((w () ^ n) • u) = f ((z • w) ^ n)
    congr 1
    funext i
    cases i
    simp [Pi.smul_apply, smul_eq_mul, mul_pow, hz, mul_comm]
  have l := integral_congr_ae ((directions_unit Unit).mono r)
  rw [l,integral_const,probReal_univ,one_smul]

end CircleRead
#print axioms CircleRead.circle_power
