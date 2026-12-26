import QuantumCommon.PulseReturnJoint

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

abbrev PulseSpace (ι κ : Type) := Matrix ι ι ℂ × Matrix κ κ ℂ

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem pulse_return (A : StarSubalgebra ℂ (PulseSpace ι κ))
    (U V B F : ℝ → PulseSpace ι κ) (q : ℝ → ℝ)
    (hU : ∀ s t, U (s+t) = U s * U t) (hV : ∀ s t, V (s+t) = V s * V t)
    (hu : ∀ s, star (U s) * U s = 1) (hv : ∀ s, star (V s) * V s = 1)
    (hB : AnalyticOnNhd ℝ B Set.univ) (hF : AnalyticAt ℝ F 0)
    (hq : Tendsto q atTop (𝓝[≠] 0)) (he : ∀ᶠ t in atTop, B t = F (q t))
    (hm : ∀ᶠ t in atTop, U t * B t * V t ∈ A) : ∀ s t, U s * B t * V s ∈ A := by
  let S := A.toSubalgebra.toSubmodule.restrictScalars ℝ
  have hs := pulse_sections_recurrent S U V hU hV hu hv
  exact pulse_decouple hs hB hF hq he hm

theorem pulse_conjugate {A : StarSubalgebra ℂ (PulseSpace ι κ)}
    {U V B : ℝ → PulseSpace ι κ} (h₀ : B 0 = 1)
    (hv : ∀ s, star (V s) * V s = 1)
    (hm : ∀ s t, U s * B t * V s ∈ A) :
    ∀ s t, U s * B t * star (U s) ∈ A := by
  intro s t
  have hs : star (U s * B 0 * V s) ∈ A := star_mem (hm s 0)
  have h := A.mul_mem (hm s t) hs
  have hV : V s * star (V s) = 1 := mul_eq_one_comm.mp (hv s)
  rw [h₀,mul_one,star_mul,← mul_assoc,mul_assoc (U s * B t),hV,mul_one] at h
  exact h

end QuantumCommon
