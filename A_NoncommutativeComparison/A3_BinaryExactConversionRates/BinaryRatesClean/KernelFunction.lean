import KernelForms
import ScaleLevi

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [Nonempty D] [DecidableEq D]

theorem kernel_poly {g : (D → ℂ) → ℝ} (c : Continuous g) (n : ℕ) :
    ∃ P : Poly D, conjPoly P = P ∧ Order 0 P ∧
      (∀ x, (ev x P).re = levelMean g (n+1) x) ∧
      ∀ x y, FramePair x y → quad (levi P x) y = momentAt g x y n := by
  obtain ⟨Q,h⟩ := symbol_integral (kernel_expand c (n+1))
  let r := sizeAt D (n+1)
  have p : conjPoly Q = Q := sym_integral h (kernel_conj g _)
  have q : Order 0 Q := order_integral h (kernel_order g _)
  refine ⟨C (r:ℂ) * Q, by rw [map_mul,conjPoly_C,p]; simp, order_smul _ q, ?_, ?_⟩
  · intro x
    rw [map_mul,ev_C,Complex.re_ofReal_mul,real_kernel h,levelMean]
  · rintro x y ⟨u,o,v⟩
    rw [levi_scale,show quad (levi Q x) y = _ from h (realLevi x y),momentAt,scaleAt,
      mul_comm ((n:ℝ)+1),mul_assoc]
    apply congrArg (fun a : ℝ => r * a)
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change quad (levi (KernelSymbol g (n+1) z) x) y = _
    rw [KernelSymbol,levi_scale,overlap_levi u o v]
    simp only [score]
    ring

end SphereCalculus
#print axioms SphereCalculus.kernel_poly
