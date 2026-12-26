import QuantumSpectral.StrongValue
import QuantumSpectral.PhaseExample

/-! A compact family of pure qubit states on the equator. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

def equatorPoint (z : Circle) : Space 2 := (2 : ℝ)⁻¹ • phaseFamily z

def equator : Set (Space 2) := range equatorPoint

theorem phase_center_family : StateFamily ({phaseState 0} : Set (Space 2)) := by
  refine ⟨singleton_nonempty _, ?_⟩
  rintro _ rfl
  exact ⟨phase_positive 0, phase_center_trace⟩

theorem equator_family : StateFamily equator := by
  refine ⟨range_nonempty _, ?_⟩
  rintro _ ⟨z,rfl⟩
  refine ⟨(phase_positive z).smul (by positivity : (0 : ℝ) ≤ 2⁻¹), ?_⟩
  rw [equatorPoint, trace_smul, phase_trace, Complex.real_smul]
  norm_num

theorem equator_compact : IsCompact equator :=
  isCompact_range (phase_continuous.const_smul ((2 : ℝ)⁻¹))

end QuantumSpectral
