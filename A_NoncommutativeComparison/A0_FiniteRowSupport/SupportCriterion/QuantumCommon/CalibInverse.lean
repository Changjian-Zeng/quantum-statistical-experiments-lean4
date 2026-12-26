import QuantumCommon.SynthesisCore

/-! Real report matrices with a prescribed preorder pattern. -/
noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- Inverting an invertible report matrix preserves every preorder pattern,
including preorders with equivalent but distinct labels. -/
theorem calib_inverse_pattern (R : τ → τ → Prop)
    (hrr : ∀ i, R i i) (hrt : ∀ i j k, R i j → R j k → R i k)
    (P : Matrix τ τ ℝ) (hu : IsUnit P.det)
    (hp : ∀ i j, P i j ≠ 0 → R i j) :
    ∀ i j, P⁻¹ i j ≠ 0 → R i j := by
  let V : Submodule ℝ (Matrix τ τ ℝ) :=
    { carrier := {M | ∀ i j, ¬ R i j → M i j = 0}
      zero_mem' := by intro i j _; rfl
      add_mem' := by
        intro A B hA hB i j h
        rw [Matrix.add_apply,hA i j h,hB i j h,add_zero]
      smul_mem' := by
        intro c A hA i j h
        rw [Matrix.smul_apply,hA i j h,smul_zero] }
  have hone : (1 : Matrix τ τ ℝ) ∈ V := by
    intro i j hij
    exact Matrix.one_apply_ne (fun h => hij (h ▸ hrr i))
  let f : Matrix τ τ ℝ →ₗ[ℝ] Matrix τ τ ℝ := LinearMap.mulLeft ℝ P
  have inv : ∀ A ∈ V, f A ∈ V := by
    intro A hA i k hik
    change (P * A) i k = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : P i j = 0
    · rw [e, zero_mul]
    · rw [hA j k (fun h => hik (hrt i j k (hp i j e) h)), mul_zero]
  have inj : Function.Injective f := by
    intro A B h
    change P * A = P * B at h
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hu] using
      congrArg (fun T => P⁻¹ * T) h
  have hres : Function.Injective (f.restrict inv) := by
    intro A B h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨A,hA⟩ := LinearMap.surjective_of_injective hres ⟨1,hone⟩
  have e : P * A.val = 1 := congrArg Subtype.val hA
  have eq : P⁻¹ = A.val := inj ((Matrix.mul_nonsing_inv P hu).trans e.symm)
  intro i j h
  by_contra hn
  exact h (by rw [eq]; exact A.property i j hn)

theorem calib_report_unit {P : ℕ → Matrix τ τ ℝ}
    (hp : Tendsto P atTop (𝓝 1)) : ∀ᶠ n in atTop, IsUnit (P n).det := by
  have h : Tendsto (fun n => (P n).det) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_id.matrix_det.continuousAt.tendsto.comp hp)
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with n hn
  exact isUnit_iff_ne_zero.mpr (ne_of_gt hn)

theorem calib_report_inv {P : ℕ → Matrix τ τ ℝ}
    (hp : Tendsto P atTop (𝓝 1)) : Tendsto (fun n => (P n)⁻¹) atTop (𝓝 1) := by
  have h : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : Matrix τ τ ℝ).det := by
    rw [Matrix.det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  simpa [Function.comp_def] using (continuousAt_matrix_inv _ h).tendsto.comp hp

theorem calib_inverse_entry {P : ℕ → Matrix τ τ ℝ}
    (hp : Tendsto P atTop (𝓝 1)) (i j : τ) :
    Tendsto (fun n => (P n)⁻¹ i j - (1 : Matrix τ τ ℝ) i j) atTop (𝓝 0) := by
  have h : Continuous (fun M : Matrix τ τ ℝ => M i j) := by fun_prop
  simpa [Function.comp_def] using (h.continuousAt.tendsto.comp (calib_report_inv hp)).sub_const
    ((1 : Matrix τ τ ℝ) i j)

end QuantumCommon
