import OriginExpansion

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def phaseField (R : Matrix ι ι ℂ) (z : ℂ) :=
  exp (z • ((1/2:ℝ) • cfc Real.log R))

theorem phase_analytic (R : Matrix ι ι ℂ) (z : ℂ) :
    AnalyticAt ℂ (phaseField R) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => w • ((1/2:ℝ) • cfc Real.log R)) z := by fun_prop
  exact (exp_analytic (𝕂 := ℂ) _).comp h

theorem phase_continuous (R : Matrix ι ι ℂ) : Continuous (phaseField R) :=
  continuous_iff_continuousAt.mpr fun z => (phase_analytic R z).continuousAt

theorem phase_zero (R : Matrix ι ι ℂ) : phaseField R 0 = 1 := by
  rw [phaseField, zero_smul, exp_zero]

theorem phase_add (R : Matrix ι ι ℂ) (z w : ℂ) :
    phaseField R (z + w) = phaseField R z * phaseField R w := by
  unfold phaseField
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl ((1/2:ℝ) • cfc Real.log R)).smul_left z).smul_right w)

theorem phase_real (R : Matrix ι ι ℂ) (x : ℝ) :
    phaseField R (x:ℂ) = targetPower R x := by
  rw [phaseField, Complex.coe_smul, smul_smul, targetPower, mul_one_div]

theorem phase_adj (R : Matrix ι ι ℂ) (t : ℝ) :
    (phaseField R (Complex.I*t))ᴴ = phaseField R (-(Complex.I*t)) := by
  have h : (cfc Real.log R).IsHermitian := cfc_predicate Real.log _
  rw [phaseField, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_smul,
    star_trivial (1/2:ℝ), h.eq, Complex.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, phaseField]

theorem phase_unitary (R : Matrix ι ι ℂ) (t : ℝ) :
    phaseField R (Complex.I*t) ∈ unitaryGroup ι ℂ := by
  apply mem_unitaryGroup_iff.mpr
  change phaseField R (Complex.I*t) * (phaseField R (Complex.I*t))ᴴ = 1
  rw [phase_adj, ← phase_add, add_neg_cancel, phase_zero]

theorem phase_strip_norm (R : Matrix ι ι ℂ) (z : ℂ) :
    ‖phaseField R z‖ = ‖targetPower R z.re‖ := by
  have h : (z.re : ℂ) + Complex.I*z.im = z := by rw [mul_comm, Complex.re_add_im]
  rw [← phase_real, ← CStarRing.norm_mul_mem_unitary (phaseField R (z.re:ℂ))
    (phase_unitary R z.im), ← phase_add, h]

theorem phase_bounded (R : Matrix ι ι ℂ) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖phaseField R z‖ ≤ C := by
  have ht : Continuous (fun x : ℝ => phaseField R (x : ℂ)) :=
    (phase_continuous R).comp Complex.continuous_ofReal
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn ht.continuousOn
  refine ⟨C, fun z hz hz' => ?_⟩
  rw [phase_strip_norm, ← phase_real]
  exact hC z.re ⟨hz, hz'⟩

variable {R : Matrix ι ι ℂ}

theorem phase_one (h : IsFaithfulState R) : phaseField R 1 = CFC.sqrt R := by
  rw [phaseField, one_smul, half_log_exp h]

theorem phase_two (h : IsFaithfulState R) : phaseField R 2 = R := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, phase_add, phase_one h,
    CFC.sqrt_mul_sqrt_self _ h.1.isStrictlyPositive.nonneg]

theorem phase_commute (h : IsFaithfulState R) (z : ℂ) : Commute (phaseField R z) R := by
  have hc : Commute (phaseField R z) (phaseField R 2) := by
    change phaseField R z * phaseField R 2 = phaseField R 2 * phaseField R z
    rw [← phase_add, ← phase_add, add_comm]
  rwa [phase_two h] at hc

theorem phase_fix (h : IsFaithfulState R) (t : ℝ) :
    phaseField R (Complex.I*t) * R * (phaseField R (Complex.I*t))ᴴ = R := by
  rw [(phase_commute h _).eq, Matrix.mul_assoc, phase_adj, ← phase_add,
    add_neg_cancel, phase_zero, Matrix.mul_one]

end LieMemory
