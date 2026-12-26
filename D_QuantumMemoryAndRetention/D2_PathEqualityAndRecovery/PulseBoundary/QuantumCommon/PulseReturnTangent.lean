import QuantumCommon.PulseReturnInner
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_inner_line {F : ℂ → Fin r → Matrix κ ι ℂ} {Z : Fin r → Matrix κ ι ℂ}
    (V : Fin r → Matrix κ ι ℂ)
    (ht : ∀ i, HasDerivAt (fun t:ℝ => F ((t:ℂ)*Complex.I) i) (Z i) 0) :
    HasDerivAt (fun t:ℝ => pulseInner V (F ((t:ℂ)*Complex.I))) (pulseInner V Z) 0 := by
  unfold pulseInner
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => ?_
  let E := (Matrix.entryLinearMap ℝ ℂ j k).toContinuousLinearMap
  exact (E.hasFDerivAt.comp_hasDerivAt (0:ℝ) (ht i)).const_mul (star (V i j k))

theorem pulse_inner_tangent {F : ℂ → Fin r → Matrix κ ι ℂ} {V Z : Fin r → Matrix κ ι ℂ}
    (ha : AnalyticAt ℂ (fun z => pulseInner V (F z)) 0)
    (ht : ∀ i, HasDerivAt (fun t:ℝ => F ((t:ℂ)*Complex.I) i) (Z i) 0)
    (hd : pulseInner V Z = 0) : deriv (fun z => pulseInner V (F z)) 0 = 0 := by
  have he : HasDerivAt (fun t : ℝ => (t:ℂ)*Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I
  have hw := ha.differentiableAt.hasDerivAt.comp_of_eq (0:ℝ) he (by simp)
  have h := hw.unique (pulse_inner_line V ht)
  rw [hd] at h
  exact (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero

end QuantumCommon
