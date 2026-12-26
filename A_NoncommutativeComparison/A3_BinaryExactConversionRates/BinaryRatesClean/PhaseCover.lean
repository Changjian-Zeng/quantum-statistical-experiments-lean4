import PhaseAverage

noncomputable section
namespace RayForms
open Matrix QCert CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem phase_total (x : ↥(typeSet D n) → D → ℂ) :
    (∑ i : ↥(typeSet D n) × (D → Fin (n+1)),
      effect (pureCoord n (phaseVector (x i.1) i.2))) =
    diagonal (fun u => ((∑ t, ((n:ℝ)+1)^Fintype.card D *
      Complex.normSq (pureCoord n (x t) u) : ℝ) : ℂ)) := by
  rw [Fintype.sum_prod_type]
  simp only [phase_sum]
  ext t u : 1
  rw [Matrix.sum_apply]
  by_cases h : t = u
  · subst u
    simp only [Matrix.smul_apply,diagonal_apply_eq,Complex.real_smul,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Complex.ofReal_sum,Complex.ofReal_mul]
  · simp [Matrix.smul_apply,diagonal_apply_ne _ h]

theorem phase_dominate (x : ↥(typeSet D n) → D → ℂ)
    (h : ∀ t, 1 ≤ ((n:ℝ)+1)^Fintype.card D * ‖pureCoord n (x t) t‖^2) :
    (1 : Sq ↥(typeSet D n)) ≤
      ∑ i : ↥(typeSet D n) × (D → Fin (n+1)), effect (pureCoord n (phaseVector (x i.1) i.2)) := by
  rw [phase_total,Matrix.le_iff,← Matrix.diagonal_one,Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  intro u
  have l := Finset.single_le_sum (f := fun t =>
    ((n:ℝ)+1)^Fintype.card D * Complex.normSq (pureCoord n (x t) u))
    (fun t _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _)) (Finset.mem_univ u)
  have e := h u
  rw [← Complex.normSq_eq_norm_sq] at e
  apply sub_nonneg.mpr
  exact Complex.le_def.mpr ⟨e.trans l,rfl⟩

theorem phase_cover (h : ∀ t : ↥(typeSet D n), ∃ x : D → ℂ, (∑ i, ‖x i‖^2) = 1 ∧
      1 ≤ ((n:ℝ)+1)^Fintype.card D * ‖pureCoord n x t‖^2) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (x : I → D → ℂ) (w : I → ℝ),
      (∀ i, ∑ j, ‖x i j‖^2 = 1) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ≤ ((n:ℝ)+1)^(2*Fintype.card D) ∧
      (1 : Sq ↥(typeSet D n)) ≤ ∑ i, w i • effect (pureCoord n (x i)) := by
  choose x hx e using h
  refine ⟨↥(typeSet D n) × (D → Fin (n+1)),inferInstance,inferInstance,
    fun i => phaseVector (x i.1) i.2,fun _ => 1,?_,fun _ => zero_le_one,?_,?_⟩
  · intro i
    simpa only [phaseVector_norm] using hx i.1
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul_right ((n+1)^Fintype.card D) (type_card D n)
  · simpa only [one_smul] using phase_dominate x e

end RayForms
#print axioms RayForms.phase_total
#print axioms RayForms.phase_dominate
#print axioms RayForms.phase_cover
