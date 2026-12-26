import SymmetricReturn.BroadProduct

noncomputable section
namespace SymmetricReturn
open AuxiliaryRadius MeasureTheory Real Set
set_option maxHeartbeats 1200000

theorem broad {u v B : ℝ} (hu : 0 < u) (hv : u < v) (hb : 0 < B) :
    ∃ w : ℝ, 0 < w ∧ ∀ K : ℝ, 0 ≤ K → ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, |x| ≤ A + K →
      (∫ y in Icc (-A) A, (curve u (x-y) - exp B * curve v (x-y)) * curve w y) < 0 := by
  have vp := hu.trans hv
  obtain ⟨w,hw,hwidth⟩ := broad_width hu hv hb
  have hvc : 0 < v*w/(v+w) := by positivity
  obtain ⟨R,hR,hcut⟩ := broad_cutoff hvc hb
  refine ⟨w,hw,fun K hK => ?_⟩
  obtain ⟨A,hA,hcover⟩ := broad_interval vp hw hR hK
  refine ⟨A,hA,fun x hx => ?_⟩
  have hi : IntegrableOn (fun y => curve u (x-y) * curve w y) (Icc (-A) A) :=
    (curve_product_integrable hu hw x).integrableOn
  have hj : IntegrableOn (fun y => curve v (x-y) * curve w y) (Icc (-A) A) :=
    (curve_product_integrable vp hw x).integrableOn
  simp only [sub_mul,mul_assoc (exp B)]
  rw [integral_sub hi (hj.const_mul (exp B)),integral_const_mul, sub_neg,
    curve_product_integral hu hw,curve_product_integral vp hw]
  have h₁ : 0 < curve (u+w) x := exp_pos _
  have h₂ : 0 < curve (v+w) x := exp_pos _
  have hcut' := hcut.trans_le (mul_le_mul_of_nonneg_left
    (curve_interval_lower hvc (hcover x hx)) (exp_pos _).le)
  refine lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (curve_interval_upper (by positivity) A _) h₁.le) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hwidth x) (by positivity)) ?_
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hcut' (mul_pos (exp_pos _) h₂))
  rw [mul_mul_mul_comm, ← exp_add, add_halves]

end SymmetricReturn
