import QuantumCommon.PulseBoundary
import QuantumCommon.PulseOrbit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] [FiniteDimensional ℂ E]
  (G : StarSubalgebra ℂ E)


def pulseRow (H D : E) := exp ((2:ℂ)⁻¹ • H) * exp D * exp ((2:ℂ)⁻¹ • H)

theorem pulse_row_mem [NormedAlgebra ℚ E] {H C D : E} (hh : H-C ∈ G) (hd : D ∈ G)
    (hc : ∀ T ∈ G, Commute C T) :
    ∃ V ∈ G, pulseRow H D = exp C * V := by
  let c := (2:ℂ)⁻¹
  let T := c • (H-C)
  have ht : T ∈ G := G.smul_mem hh c
  have hT := pulse_exp G ht
  have he := pulse_exp G hd
  have ha : Commute (c • C) T := (hc T ht).smul_left c
  have hb : exp (c • H) = exp (c • C) * exp T := by
    rw [← exp_add_of_commute ha]
    unfold T
    rw [← smul_add,add_sub_cancel]
  have h₁ : Commute (exp T) (exp (c • C)) := ((hc (exp T) hT).smul_left c).symm.exp_right
  have h₂ : Commute (exp D) (exp (c • C)) := ((hc (exp D) he).smul_left c).symm.exp_right
  have h₃ : exp (c • C) * exp (c • C) = exp C := by
    rw [← exp_add_of_commute (Commute.refl _),← add_smul,
      show c+c=1 by unfold c;norm_num,one_smul]
  refine ⟨_,mul_mem (mul_mem hT he) hT,?_⟩
  change exp (c • H) * exp D * exp (c • H) = _
  rw [hb,← mul_assoc, mul_assoc _ (exp D) (exp (c • C)),h₂.eq,
    ← mul_assoc, mul_assoc _ (exp T) (exp (c • C)),h₁.eq,← mul_assoc,h₃]
  simp only [mul_assoc]

end QuantumCommon
