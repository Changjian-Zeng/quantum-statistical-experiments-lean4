import LieMemoryRecurrence
import LineFamilies

noncomputable section
namespace LieMemory
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Ω : Type} {d : ℕ}

def anchorField (H : Space d) (S : Ω → LineData d) (x : Ω) (z : ℂ) :=
  exp (z • ((1/2:ℝ) • H)) * lineField S x z

theorem anchor_deriv (H : Space d) (S : Ω → LineData d) (x : Ω) :
    HasDerivAt (anchorField H S x) ((1/2:ℝ) • H + deriv (lineField S x) 0) 0 := by
  have h := line_normalized S x
  simpa only [anchorField,zero_smul,exp_zero,Matrix.one_mul,Matrix.mul_one,h.1] using!
    (hasDerivAt_exp_smul_const ((1/2:ℝ) • H) (0:ℂ)).mul h.2.hasDerivAt

theorem anchor_normalized (H : Space d) (S : Ω → LineData d) :
    normalizedField (anchorField H S) := by
  intro x
  refine ⟨?_,(anchor_deriv H S x).differentiableAt⟩
  rw [anchorField,zero_smul,exp_zero,Matrix.one_mul,(line_normalized S x).1]

theorem anchor_double (H : Space d) (S : Ω → LineData d) (x : Ω) :
    doubledField (anchorField H S) x = H + doubledField (lineField S) x := by
  rw [doubledField,(anchor_deriv H S x).deriv,smul_add,two_smul ℂ,← add_smul]
  norm_num [doubledField]

theorem anchor_axial (H : Space d) (S : Ω → LineData d) (x : Ω) (t : ℝ) :
    anchorField H S x (Complex.I*t) = turn H t * lineField S x (Complex.I*t) := by
  rw [anchorField,turn,mul_smul,Complex.coe_smul,smul_comm Complex.I t]

theorem anchor_unitary {H : Space d} (hh : H.IsHermitian)
    (S : Ω → LineData d) (x : Ω) (t : ℝ) :
    anchorField H S x (Complex.I*t) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [anchor_axial]
  exact (Matrix.unitaryGroup (Fin d) ℂ).mul_mem (turn_unitary hh t) ((S x).pair.axial t)

theorem anchor_smooth {p : ℕ} (H : Space d) (S : Coordinates p → LineData d)
    {t : ℝ} {x : Coordinates p}
    (hs : ContDiffAt ℝ 2 (fun y : ℝ × Coordinates p => lineField S y.2 (Complex.I*y.1)) (t,x)) :
    ContDiffAt ℝ 2 (fun y : ℝ × Coordinates p =>
      anchorField H S y.2 (Complex.I*y.1)) (t,x) := by
  have ha : AnalyticAt ℝ (fun s : ℝ => s • (Complex.I • ((1/2:ℝ) • H))) t := by fun_prop
  have hb : ContDiffAt ℝ 2 (turn H) t := ((exp_analytic (𝕂 := ℝ) _).comp ha).contDiffAt
  simp only [anchor_axial]
  exact (hb.comp (t,x) contDiffAt_fst).mul hs

end LieMemory
