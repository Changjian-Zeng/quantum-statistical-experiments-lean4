import RayTransfer

noncomputable section
namespace CircleLimits
open Matrix Real QCert JointGrid PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

theorem matrix_mix {L : Type} {I : Type*} {p : I → L → ℝ} {N : I → ∀ W : Packet L, Sq W.D}
    (n : ∀ i, Compatible (N i)) (W : Packet L) (x : W.D → ℂ) (u : star x ⬝ᵥ x = 1)
    (f : ∀ i j, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ ε : ℝ, 0 < ε → ∀ s t : ℝ, 0 < s → 0 < t →
        ∃ k, p k = a • p i + b • p j ∧ exp (a * log s + b * log t - ε) • (N k W)⁻¹ ≤
          (a * s) • (N i W)⁻¹ + (b * t) • (N j W)⁻¹) :
    Mixes p (sectionValue N W x) := by
  intro i j a b ha hb ab ε he
  let q := fun l => inverseForm (N l W) x
  have pos (l : I) : 0 < q l := inverse_pos ((n l).pos W) u
  obtain ⟨k, eq, le⟩ := f i j a b ha hb ab ε he (q i)⁻¹ (q j)⁻¹
    (inv_pos.mpr (pos i)) (inv_pos.mpr (pos j))
  refine ⟨k, eq, ?_⟩
  have h := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp le).dotProduct_mulVec_nonneg x)).1
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, Complex.sub_re, Complex.add_re, ← Complex.coe_smul, smul_eq_mul,
    Complex.re_ofReal_mul, sub_nonneg] at h
  change exp (a * log (q i)⁻¹ + b * log (q j)⁻¹ - ε) * q k ≤
    a * (q i)⁻¹ * q i + b * (q j)⁻¹ * q j at h
  rw [mul_assoc a, mul_assoc b, inv_mul_cancel₀ (pos i).ne', inv_mul_cancel₀ (pos j).ne',
    mul_one, mul_one, ab, log_inv, log_inv] at h
  have bound := log_le_log (mul_pos (exp_pos _) (pos k)) h
  rw [log_mul (exp_pos _).ne' (pos k).ne', log_exp, log_one] at bound
  change log (q k) ≤ a * log (q i) + b * log (q j) + ε
  linarith only [bound]

end CircleLimits
#print axioms CircleLimits.matrix_mix
