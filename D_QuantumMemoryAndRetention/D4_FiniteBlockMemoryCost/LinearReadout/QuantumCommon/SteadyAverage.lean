import QuantumCommon.SteadyTrace

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {E : Type} [Fintype E] [DecidableEq E]
variable {β : Type} [Fintype β] [DecidableEq β]

open Real
open scoped Classical

variable {I : Type} [Fintype I]

/-- Real part of the trace pairing. -/
def steadyValue (Z A : Matrix F F ℂ) : ℝ := (A * Z).trace.re

def jointField (P : Matrix F F ℂ) (D : Matrix β β ℂ) : Matrix (F × β) (F × β) ℂ :=
  P ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix F F ℂ) ⊗ₖ D

theorem steady_cancel {ρ : Matrix F F ℂ} {ω : Matrix β β ℂ}
    {Ω : Matrix (E × β) (E × β) ℂ}
    (hρ : IsQuantumState ρ) (hw : IsQuantumState ω) (hf : auxMarginal Ω = ω)
    (Z : Matrix (E × β) (E × β) ℂ) (R P : Matrix F F ℂ) (Q : Matrix E E ℂ)
    (D W : Matrix β β ℂ) :
    steadyValue Ω (Z - jointField Q D) +
      steadyValue (ρ ⊗ₖ ω) (jointField P D - jointField R W) =
    steadyValue Ω (Z - (1 : Matrix E E ℂ) ⊗ₖ W) -
      steadyValue Ω (Q ⊗ₖ (1 : Matrix β β ℂ)) + steadyValue ρ P - steadyValue ρ R := by
  unfold steadyValue jointField
  simp only [Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add,
    steady_trace ρ ω Ω hρ hf,steady_system ρ ω hw, Complex.sub_re, Complex.add_re]
  ring

theorem steady_average {Z : Matrix F F ℂ} (hz : Z.trace = 1)
    (p : I → ℝ) (P : I → Matrix F F ℂ) (a : ℝ) :
    steadyValue Z ((∑ i, (p i : ℂ) • P i) + (a:ℂ) • (1 : Matrix F F ℂ)) =
    (∑ i, p i * steadyValue Z (P i)) + a := by
  simp [steadyValue,Matrix.add_mul,Matrix.sum_mul,trace_sum,trace_smul,
    Complex.re_sum,hz]

theorem steady_weighted {ρ : Matrix F F ℂ} {ω : Matrix β β ℂ}
    {Ω : Matrix (E × β) (E × β) ℂ}
    (hρ : IsQuantumState ρ) (hw : IsQuantumState ω) (hf : auxMarginal Ω = ω)
    (p : I → ℝ) (hp : ∑ i, p i = 1)
    (Z : Matrix (E × β) (E × β) ℂ)
    (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ) (D : I → Matrix β β ℂ)
    (W : Matrix β β ℂ) (a b : ℝ)
    (R : Matrix F F ℂ) (S : Matrix (E × β) (E × β) ℂ)
    (hr : R = (∑ i, (p i:ℂ) • P i) + (a:ℂ) • (1 : Matrix F F ℂ))
    (hs : S = (∑ i, (p i:ℂ) • (Q i ⊗ₖ (1 : Matrix β β ℂ))) + (b:ℂ) • 1 +
      (1 : Matrix E E ℂ) ⊗ₖ W) :
    (∑ i, p i * (steadyValue Ω (Z - jointField (Q i) (D i)) +
      steadyValue (ρ ⊗ₖ ω) (jointField (P i) (D i) - jointField R W))) =
    steadyValue Ω (Z - S) - (a - b) := by
  have ho : Ω.trace = 1 := by rw [← aux_marginal_trace,hf,hw.2]
  have he : ∀ A B : Matrix (E × β) (E × β) ℂ,
      steadyValue Ω (A - B) = steadyValue Ω A - steadyValue Ω B := by
    intro A B
    simp [steadyValue,Matrix.sub_mul]
  simp only [steady_cancel hρ hw hf, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hp, one_mul, ← Finset.sum_mul, hp, one_mul,
    hr, hs, sub_add_eq_sub_sub, he, he, he, steady_average hρ.2, steady_average ho]
  ring

end QuantumCommon
