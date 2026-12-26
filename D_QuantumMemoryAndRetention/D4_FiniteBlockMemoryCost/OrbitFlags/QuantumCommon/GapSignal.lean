import QuantumCommon.GapAlias
import QuantumCommon.GapField

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {q M N p U : ℕ} {μ τ : ℝ}
    {w : J → I → ℝ} {x : I → ℝ}

omit [Fintype J] in
theorem field_modes
    {c : ℤ → ℂ} (hs : ∀ y, (gapSmooth N p y : ℂ) = ∑ l ∈ gapModes (p*N),
        c l * gapPhase ((l:ℝ)*y))
    (w : J → I → ℝ) (x : I → ℝ) (τ : ℝ) (j : J) (b : Fin U) (r : ℕ) (q : ℕ) :
    (∑ a : Fin q, (gapField N p q U w x τ j b a : ℂ) * (gapPhase (gridArg q a)) ^ r) =
    ∑ l ∈ gapModes (p*N), c l * gapPhase ((l:ℝ)*gridArg U b) *
      probeChar w x (-(l:ℝ)*τ) j * aliasCoeff q (l + r) := by
  have h (a : Fin q) (i : I) (l : ℤ) :
      (w j i : ℂ) * (c l * gapPhase ((l:ℝ)*(gridArg U b+gridArg q a - τ*x i))) *
        gapPhase (gridArg q a) ^ r =
      c l * gapPhase ((l:ℝ)*gridArg U b) *
        ((w j i : ℂ) * gapPhase (-(l:ℝ)*τ*x i)) *
        gapPhase (((l+(r:ℤ):ℤ):ℝ)*gridArg q a) := by
    rw [gap_phase_pow]
    calc
      _ = (c l * (w j i : ℂ)) *
          (gapPhase ((l:ℝ)*(gridArg U b+gridArg q a - τ*x i)) *
            gapPhase ((r:ℝ) * gridArg q a)) := by ring
      _ = (c l * (w j i : ℂ)) *
          (gapPhase ((l:ℝ)*gridArg U b) * gapPhase (-(l:ℝ)*τ*x i) *
            gapPhase (((l+(r:ℤ):ℤ):ℝ)*gridArg q a)) := by
        simp only [phase_add]
        push_cast
        ring_nf
      _ = _ := by ring
  simp only [gapField,Complex.ofReal_sum,Complex.ofReal_mul,hs,Finset.mul_sum,
    Finset.sum_mul,h,probeChar,aliasCoeff]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q))) (t := gapModes (p*N))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]

end QuantumCommon
