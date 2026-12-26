import InteriorMap

noncomputable section
namespace LieMemory
open Filter Topology

theorem local_slice {p k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {r : Coordinates p → F} {z : Coordinates p}
    (sm : ContDiffAt ℝ 2 r z) (sur : Function.Surjective (fderiv ℝ r z)) (Y : Fin k → F) :
    ∃ g : Coordinates k → Coordinates p, g 0 = z ∧ ContDiffAt ℝ 2 g 0 ∧
      ∀ᶠ x in 𝓝 (0 : Coordinates k), r (g x) = r z + tangent Y x := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨A,ha⟩ := LinearMap.exists_rightInverse_of_surjective (fderiv ℝ r z).toLinearMap
    (LinearMap.range_eq_top.mpr sur)
  let R := A.toContinuousLinearMap
  let L (w : F) := z + R w
  have l0 : L 0 = z := by simp [L]
  have ls (w : F) : ContDiffAt ℝ 2 L w := contDiffAt_const.add R.contDiff.contDiffAt
  have ld : HasFDerivAt L R 0 := R.hasFDerivAt.const_add z
  let f := r ∘ L
  have fs : ContDiffAt ℝ 2 f 0 := by
    apply ContDiffAt.comp _ _ (ls 0)
    rwa [l0]
  have fd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) 0 := by
    have h : HasFDerivAt r (fderiv ℝ r z) (L 0) := by
      rw [l0]
      exact (sm.differentiableAt (by norm_num)).hasFDerivAt
    have e : (fderiv ℝ r z).comp R = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      exact ContinuousLinearMap.ext fun w => LinearMap.congr_fun ha w
    rw [← e]
    exact h.comp 0 ld
  let h := fs.localInverse fd (by norm_num)
  have h0 : h (f 0) = 0 := fs.localInverse_apply_image fd _
  have hs : ContDiffAt ℝ 2 h (f 0) := fs.to_localInverse fd _
  have hr : ∀ᶠ w in 𝓝 (f 0), f (h w) = w :=
    (fs.hasStrictFDerivAt fd (by norm_num)).eventually_right_inverse
  let q (x : Coordinates k) := f 0 + tangent Y x
  have q0 : q 0 = f 0 := by simp [q]
  have qs : ContDiffAt ℝ 2 q 0 := contDiffAt_const.add (tangent Y).contDiff.contDiffAt
  refine ⟨L ∘ h ∘ q,?_,?_,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,q0,h0,l0]
  · exact (ls _).comp _ ((show ContDiffAt ℝ 2 h (q 0) by rwa [q0]).comp _ qs)
  · have t : Tendsto q (𝓝 0) (𝓝 (f 0)) := q0 ▸ qs.continuousAt.tendsto
    filter_upwards [t.eventually hr] with x hx
    have e : f 0 = r z := congrArg r l0
    rw [← e]
    exact hx

end LieMemory
