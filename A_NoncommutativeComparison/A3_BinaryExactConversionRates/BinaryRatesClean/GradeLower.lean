import WordGrades

noncomputable section
namespace SphereMoments
open CircleLimits

variable {D : Type} [Fintype D] [DecidableEq D]
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def descends (x : D → ℂ) (m : ℕ) (F : E →ₗ[ℝ] FieldSpace D) (n : ℕ)
    (y : FieldSpace D) : Prop :=
  ∃ z, (((n : ℝ) + 1) * ((m : ℝ) + n + Fintype.card D)) • y - F z ∈ wordGrades x m n

theorem grade_lower {x : D → ℂ} {m : ℕ} {F : E →ₗ[ℝ] FieldSpace D}
    (a : ∀ n i j c, descends x m F n (monomialPair m (n+1) i j c))
    (b : ∀ j, symmetricWord D m j → descends x m F 0 (driftEval x m j))
    (n : ℕ) (y : FieldSpace D) (hy : y ∈ wordGrades x m (n+1)) :
    descends x m F n y := by
  rw [wordGrades] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, j, c, rfl⟩ | ⟨rfl, j, hj, rfl⟩
    · exact a n i j c
    · exact b j hj
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨z, hz⟩ := hu
    obtain ⟨w, hw⟩ := hv
    refine ⟨z + w, ?_⟩
    rw [smul_add (M := ℝ) _ u v, map_add, add_sub_add_comm]
    exact (wordGrades x m n).add_mem hz hw
  | smul r u _ hu =>
    obtain ⟨z, hz⟩ := hu
    refine ⟨r • z, ?_⟩
    rw [map_smul, smul_comm _ r, ← smul_sub]
    exact (wordGrades x m n).smul_mem r hz

theorem grade_base (x : D → ℂ) {m : ℕ} {F : E →ₗ[ℝ] FieldSpace D}
    (h : ∀ j, symmetricWord D m j → wordEval m j ∈ F.range) :
    wordGrades x m 0 ≤ F.range := by
  rw [wordGrades]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  exact h j hj

end SphereMoments

#print axioms SphereMoments.descends
#print axioms SphereMoments.grade_lower
#print axioms SphereMoments.grade_base
