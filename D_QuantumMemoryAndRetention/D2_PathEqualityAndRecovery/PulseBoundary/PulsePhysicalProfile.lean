import PulseRegularEdge
import PulseEnvelope

noncomputable section
namespace QuantumCommon
open LieMemory Matrix MeasureTheory Filter Topology NormedSpace Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  (f : PulseEnvelope J) (P : J → Space d)

def pulseRowAt (z : ℂ) := f.row z.im

def pulseHeightAt (z : ℂ) := f.height z.im

omit [Fintype J] in
theorem pulse_schedule_from_envelope :
    PulseSchedule f.anchor (pulseRowAt f) (pulseHeightAt f) := by
  refine ⟨fun z _ => f.range z.im,fun j hj => ?_⟩
  obtain ⟨t,h1,h2⟩ := f.cover j hj
  exact ⟨t,by simpa [pulseRowAt] using h1,by simpa [pulseHeightAt] using h2⟩

def pulseSourceLine :=
  pulseLine f (CFC.log (P f.anchor)) (fun j => pulseDirection (P f.anchor) (P j))
    (fun _ => IsSelfAdjoint.log)

def pulseOperator := pulseAnchored (pulseSourceLine f P) (CFC.log (P f.anchor))
def pulseGenerator := pulseSlope (pulseSourceLine f P) (CFC.log (P f.anchor))
def pulseReading := pulseRate (pulseGenerator f P)

theorem pulse_anchor_split (H : Space d) (u : ℝ) :
    exp ((((1:ℂ) + Complex.I * (u:ℂ))/2) • H) =
      exp ((2:ℂ)⁻¹ • H) * turn H u := by
  let _ : NormedAlgebra ℚ (Space d) := .restrictScalars ℚ ℂ _
  have e : turn H u = exp ((Complex.I * u / 2) • H) := by
    rw [turn,← Complex.coe_smul u,← Complex.coe_smul (1/2:ℝ),smul_smul,smul_smul]
    push_cast
    congr 2
    ring
  rw [e,← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _),← add_smul]
  congr 2
  ring

theorem pulse_physical_edge (hp : ∀ j, (P j).PosDef) (u : ℝ) :
    pulseOperator f P (1 + Complex.I * u) * (pulseOperator f P (1 + Complex.I * u))ᴴ =
      pulseMean (P f.anchor) (P (f.row u)) (f.height u) := by
  let H := CFC.log (P f.anchor)
  let S := pulseSourceLine f P
  let U := turn H u
  let V := exp ((2:ℂ)⁻¹ • H)
  let T := pulseExtension S (1 + Complex.I * u)
  let M := f.height u • pulseDirection (P f.anchor) (P (f.row u))
  have hh : H.IsHermitian := IsSelfAdjoint.log
  have hv : Vᴴ = V := by
    change star (exp ((2:ℂ)⁻¹ • H)) = _
    rw [star_exp,star_smul,show star H = H from hh]
    simp [V]
  have hu : U * Uᴴ = 1 := (turn_unitary hh u).2
  have hs : ContDiff ℝ 1 S.P := pulse_line_smooth _ _ _ _
  have ht : T * Tᴴ = Uᴴ * exp M * U :=
    (pulse_boundary_value S hs u).trans (pulse_line_edge _ _ _ hh _ u)
  rw [pulseOperator,pulseAnchored,pulse_anchor_split,pulse_mean (hp _) (hp _)]
  change V * U * T * (V * U * T)ᴴ = V * exp M * V
  rw [conjTranspose_mul,conjTranspose_mul,hv,Matrix.mul_assoc (V * U) T,
    ← Matrix.mul_assoc T Tᴴ,ht]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul,← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]

theorem pulse_physical_profile (hp : ∀ j, (P j).PosDef) :
    PulseProfile (verticalStrip (-1) 1) f.anchor (pulseRowAt f) (pulseHeightAt f)
      P (pulseOperator f P) (pulseGenerator f P) := by
  refine ⟨hp,pulse_anchored_factor _ IsSelfAdjoint.log (pulse_line_smooth _ _ _ _),?_,
    pulse_anchored_tip _ _ f.compact (pulse_line_outside _ _ _ _)⟩
  intro z hz
  rw [pulse_right_form hz,pulse_physical_edge f P hp]
  simp [pulseRowAt,pulseHeightAt]

theorem pulse_generator_hermitian : (pulseGenerator f P).IsHermitian := by
  let H := CFC.log (P f.anchor)
  let S := pulseSourceLine f P
  have eq : pulseAnchored S H =ᶠ[𝓝 0] anchorField H (fun _ : Unit => S) () := by
    have hc : Continuous (fun z : ℂ => |z.re|) := Complex.continuous_re.abs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show |(0:ℂ).re| < 1 by simp))]
      with z hz
    exact pulse_anchored_interior S H hz
  change ((2:ℂ) • deriv (pulseAnchored S H) 0).IsHermitian
  rw [eq.deriv_eq]
  change (doubledField (anchorField H (fun _ : Unit => S)) ()).IsHermitian
  rw [anchor_double]
  exact (show H.IsHermitian from IsSelfAdjoint.log).add (line_hermitian _ _)

end QuantumCommon
