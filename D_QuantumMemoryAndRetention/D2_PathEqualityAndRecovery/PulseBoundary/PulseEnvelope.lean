import ExpLine
import AnchorField

noncomputable section
namespace QuantumCommon
open LieMemory Matrix MeasureTheory NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Each row's amplitude is continuously differentiable. The active row may
change at zero amplitude. -/
structure PulseEnvelope (J : Type) [DecidableEq J] where
  anchor : J
  row : ℝ → J
  height : ℝ → ℝ
  range : ∀ t, height t ∈ Set.Icc (0:ℝ) 1
  cover : ∀ j, j ≠ anchor → ∃ t, row t = j ∧ 0 < height t
  smooth : ∀ j, ContDiff ℝ 1 (fun t => if row t = j then height t else 0)
  compact : HasCompactSupport height

variable (f : PulseEnvelope J) (H : Space d) (D : J → Space d)

def pulseContrast (u : ℝ) :=
  (turn H u)ᴴ * (f.height u • D (f.row u)) * turn H u

theorem pulse_contrast_regular : ContDiff ℝ 1 (pulseContrast f H D) := by
  have e : (fun u => f.height u • D (f.row u)) =
      (fun u => ∑ j, (if f.row u = j then f.height u else 0) • D j) := by
    funext u
    simp [ite_smul]
  have g : ContDiff ℝ 1 (fun u => f.height u • D (f.row u)) := by
    rw [e]
    exact ContDiff.sum fun j _ => (f.smooth j).smul contDiff_const
  have ht : ContDiff ℝ 1 (turn H) := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    have a : AnalyticAt ℝ (fun u : ℝ => u • (Complex.I • ((1/2:ℝ) • H))) t := by fun_prop
    exact ((exp_analytic (𝕂 := ℝ) _).comp a).contDiffAt
  have hv : ContDiff ℝ 1 (fun u => (turn H u)ᴴ) :=
    (starL' ℝ : Space d ≃L[ℝ] Space d).toContinuousLinearMap.contDiff.comp ht
  exact (hv.mul g).mul ht

omit [Fintype J] in
theorem pulse_contrast_hermitian (hd : ∀ i, (D i).IsHermitian) (u : ℝ) :
    (pulseContrast f H D u).IsHermitian := by
  unfold pulseContrast IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ((hd _).smul (star_trivial (f.height u))).eq,Matrix.mul_assoc]

omit [Fintype J] in
theorem pulse_contrast_off (u : ℝ) (hu : u ∉ tsupport f.height) :
    pulseContrast f H D u = 0 := by
  rw [pulseContrast,image_eq_zero_of_notMem_tsupport hu,zero_smul,Matrix.mul_zero,Matrix.zero_mul]

theorem pulse_contrast_bounded :
    ∃ B : ℝ, ∀ u, ‖pulseContrast f H D u‖ ≤ B := by
  have hc : IsCompact (tsupport f.height) := f.compact
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (pulse_contrast_regular f H D).continuous.continuousOn
  refine ⟨max B 0,fun u => ?_⟩
  by_cases h : u ∈ tsupport f.height
  · exact (hB u h).trans (le_max_left _ _)
  · rw [pulse_contrast_off f H D u h,norm_zero]
    exact le_max_right _ _

def pulseLine (hd : ∀ i, (D i).IsHermitian) : LineData d :=
  expLine (pulse_contrast_regular f H D).continuous.measurable
    (pulse_contrast_hermitian f H D hd) (pulse_contrast_bounded f H D).choose_spec

theorem pulse_line_smooth (hd : ∀ i, (D i).IsHermitian) :
    ContDiff ℝ 1 (pulseLine f H D hd).P := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  exact (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp t
    (pulse_contrast_regular f H D).contDiffAt

theorem pulse_line_outside (hd : ∀ i, (D i).IsHermitian) :
    ∀ u ∉ tsupport f.height, (pulseLine f H D hd).P u = 1 := by
  intro u hu
  change exp (pulseContrast f H D u) = _
  rw [pulse_contrast_off f H D u hu,exp_zero]

theorem pulse_line_edge (hh : H.IsHermitian) (hd : ∀ i, (D i).IsHermitian) (u : ℝ) :
    (pulseLine f H D hd).P u =
      (turn H u)ᴴ * exp (f.height u • D (f.row u)) * turn H u := by
  let V : (Space d)ˣ :=
    ⟨turn H u,(turn H u)ᴴ, (turn_unitary hh u).2, (turn_unitary hh u).1⟩
  exact Matrix.exp_units_conj' V _

end QuantumCommon
