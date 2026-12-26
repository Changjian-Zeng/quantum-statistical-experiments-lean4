import TraceFamily

noncomputable section
namespace LieMemory
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {V : Submodule ℝ (Space d)} {X Y : Space d}

theorem complex_exp_stable (cl : ClosedUnderAction V)
    (hx : X ∈ V) (hy : Y ∈ complexForm V) :
    exp X * Y * exp (-X) ∈ complexForm V := by
  have h : ∀ A ∈ (complexForm V).restrictScalars ℝ,
      -(-X) * A + A * (-X) ∈ (complexForm V).restrictScalars ℝ := by
    intro A ha
    rw [neg_neg,Matrix.mul_neg,← sub_eq_add_neg]
    exact bracket_closed cl (real_part_mem hx) ha
  simpa only [neg_neg] using!
    site_conjugation (W := (complexForm V).restrictScalars ℝ) (-X) Y h hy

theorem projection_exp_commute (cl : ClosedUnderAction V) (hx : X ∈ V)
    (Q : Space d →ₗ[ℂ] Space d)
    (hn : ∀ A ∈ complexForm V, (∀ B ∈ complexForm V, trace (A * B) = 0) → A = 0)
    (hQ : ∀ A, Q A ∈ complexForm V)
    (horth : ∀ A, ∀ B ∈ complexForm V, trace ((A - Q A) * B) = 0)
    (Z : Space d) :
    Q (exp X * Z * (exp X)⁻¹) = exp X * Q Z * (exp X)⁻¹ := by
  rw [← Matrix.exp_neg]
  apply sub_eq_zero.mp
  refine hn _ ((complexForm V).sub_mem (hQ _) (complex_exp_stable cl hx (hQ Z))) ?_
  intro B hb
  have back : exp (-X) * B * exp X ∈ complexForm V := by
    simpa only [neg_neg] using complex_exp_stable cl (V.neg_mem hx) hb
  have r : trace ((exp X * (Z - Q Z) * exp (-X)) * B) = 0 := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (exp X)]
    simp only [Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using horth Z _ back
  have s := horth (exp X * Z * exp (-X)) B hb
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,trace_sub,sub_eq_zero] at r
  rw [Matrix.sub_mul,trace_sub,sub_eq_zero] at s
  rw [Matrix.sub_mul,trace_sub,sub_eq_zero]
  exact s.symm.trans r

end LieMemory
