import QuantumCommon.PulseReturnPresented

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Set ℂ} {A : ℂ → PulseSpace ι κ} {H D : PulseSpace ι κ} {u r : ℝ}

def pulseBaseline (H : PulseSpace ι κ) (A : ℂ → PulseSpace ι κ) (z : ℂ) :=
  exp (-(z/2) • H) * A z

def pulseGood (Ω : Set ℂ) (A : ℂ → PulseSpace ι κ) (u r : ℝ) (M : PulseSpace ι κ) : Prop :=
  ∃ (R : PulseSpace ι κ) (z : ℕ → ℂ), 0 < r ∧
    (∀ᶠ k in atTop, z k ∈ Ω) ∧ Tendsto z atTop (𝓝 (1+(u:ℂ)*Complex.I)) ∧
    Tendsto (fun k => A (z k)) atTop (𝓝 R) ∧ R * star R = M

theorem pulse_baseline_cancel (hh : star H = H) (u : ℝ) :
    exp (-((1+(u:ℂ)*Complex.I)/2) • H) * exp ((2:ℂ)⁻¹ • H) =
      star (pulseRotation H u) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (PulseSpace ι κ)
  rw [← exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _),← add_smul,
    pulse_rotation_adjoint hh,pulseRotation,smul_neg,← neg_smul]
  congr 2
  ring

theorem pulse_baseline_edge (hh : star H = H)
    (hg : pulseGood Ω A u r (pulseRow H (r • D))) :
    pulseEdge Ω (pulseBaseline H A) (pulseRotation H) D := by
  obtain ⟨R,z,hr,hm,hz,hR,he⟩ := hg
  let V := exp (-((1+(u:ℂ)*Complex.I)/2) • H)
  let J := exp ((2:ℂ)⁻¹ • H)
  have hj : star J = J := by
    unfold J
    rw [star_exp,star_smul,hh]
    simp
  have hv : V * J = star (pulseRotation H u) := pulse_baseline_cancel hh u
  have hv' : J * star V = pulseRotation H u := by
    simpa only [star_mul,hj,star_star] using congrArg star hv
  refine ⟨u,r,V*R,z,hr,hm,?_,?_⟩
  · have ht : Tendsto (fun k => -(z k / 2) • H) atTop
        (𝓝 (-((1+(u:ℂ)*Complex.I)/2) • H)) :=
      (hz.div_const 2).neg.smul tendsto_const_nhds
    exact ((exp_analytic (𝕂:=ℂ) _).continuousAt.tendsto.comp ht).mul hR
  · change R * star R = J * exp (r • D) * J at he
    rw [star_mul,← mul_assoc,mul_assoc V R,he,← mul_assoc,← mul_assoc,hv,
      mul_assoc _ J,hv']

end QuantumCommon
