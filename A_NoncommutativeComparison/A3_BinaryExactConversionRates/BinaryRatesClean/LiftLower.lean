import ShellLift

noncomputable section
namespace SphereMoments

variable {D : Type} [Fintype D]
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem lifted_range {F : E →ₗ[ℝ] FieldSpace D} {y : FieldSpace D}
    (h : ∃ z, Vanishes (y - F z)) : y ∈ (liftedBase F).range := by
  obtain ⟨z, e⟩ := h
  refine ⟨(z, ⟨y - F z, e⟩), ?_⟩
  change F z + (y - F z) = y
  abel

theorem lifted_lower [DecidableEq D] {x : D → ℂ} {m : ℕ} {F : E →ₗ[ℝ] FieldSpace D}
    {n : ℕ} {y : FieldSpace D} (h : lowerOn x m F n y) :
    descends (E := E × ↥(vanishSpace D)) x m (liftedBase F) n y := by
  obtain ⟨z, g, hg, e⟩ := h
  let p := (((n:ℝ)+1)*((m:ℝ)+n+Fintype.card D)) • y
  refine ⟨(z, ⟨p - F z - g, e⟩), ?_⟩
  change p - (F z + (p - F z - g)) ∈ wordGrades x m n
  rwa [show p - (F z + (p - F z - g)) = g by abel]

theorem lifted_eq (F T : E →ₗ[ℝ] FieldSpace D) (t : ℝ)
    (z : E × ↥(vanishSpace D)) (k : FieldSpace D) :
    Vanishes (((liftedBase F + t • liftedTerm T) z - k) - ((F + t • T) z.1 - k)) := by
  change Vanishes ((F z.1 + z.2.val + t • T z.1 - k) - (F z.1 + t • T z.1 - k))
  rw [show (F z.1 + z.2.val + t • T z.1 - k) - (F z.1 + t • T z.1 - k) = z.2.val by abel]
  exact z.2.property

end SphereMoments

#print axioms SphereMoments.lifted_range
#print axioms SphereMoments.lifted_lower
#print axioms SphereMoments.lifted_eq
