import ArcHeight
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
namespace LieMemory
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem arc_weighted_substitution {s : Set ℝ} {f d w h : ℝ → ℝ}
    (hs : MeasurableSet s) (bij : BijOn f s univ)
    (df : ∀ x ∈ s, HasDerivAt f (d x) x) (pos : ∀ x ∈ s, 0 < d x)
    (weight : ∀ x ∈ s, d x * w (f x) = h x) (D : ℝ → E) :
    (IntegrableOn (fun x => h x • D (f x)) s ↔ Integrable (fun u => w u • D u)) ∧
    (∫ x in s, h x • D (f x)) = ∫ u, w u • D u := by
  let P := fun u => w u • D u
  have der : ∀ x ∈ s, HasDerivWithinAt f (d x) s x :=
    fun x hx => (df x hx).hasDerivWithinAt
  have eq : EqOn (fun x => h x • D (f x)) (fun x => |d x| • P (f x)) s := by
    intro x hx
    dsimp only [P]
    rw [abs_of_pos (pos x hx),smul_smul,weight x hx]
  have i := integrableOn_image_iff_integrableOn_abs_deriv_smul hs der bij.injOn P
  have j := integral_image_eq_integral_abs_deriv_smul hs der bij.injOn P
  rw [bij.image_eq,integrableOn_univ] at i
  rw [bij.image_eq,setIntegral_univ] at j
  exact ⟨(integrableOn_congr_fun eq hs).trans i.symm,(setIntegral_congr_fun hs eq).trans j.symm⟩

theorem rightArc_substitution (D : ℝ → E) :
    (IntegrableOn (fun x => (Real.pi * jacCos x) • D (rightArc x))
      (Ioo (-(1:ℝ)/4) (1/4)) ↔ Integrable (fun u => rightDensity u • D u)) ∧
    (∫ x in Ioo (-(1:ℝ)/4) (1/4), (Real.pi * jacCos x) • D (rightArc x)) =
      ∫ u, rightDensity u • D u :=
  arc_weighted_substitution (w := rightDensity) (h := fun x => Real.pi * jacCos x)
    (d := fun x => 4 / jacCos x) measurableSet_Ioo rightArc_bij
    rightArc_deriv (fun x hx => div_pos (by norm_num) (jacCos_pos x hx)) rightArc_density D

theorem rightArc_integrable_iff (D : ℝ → E) :
    IntegrableOn (fun x => (Real.pi * jacCos x) • D (rightArc x))
      (Ioo (-(1:ℝ)/4) (1/4)) ↔ Integrable (fun u => rightDensity u • D u) :=
  (rightArc_substitution D).1

theorem rightArc_integral (D : ℝ → E) :
    (∫ x in Ioo (-(1:ℝ)/4) (1/4), (Real.pi * jacCos x) • D (rightArc x)) =
      ∫ u, rightDensity u • D u :=
  (rightArc_substitution D).2

end LieMemory
