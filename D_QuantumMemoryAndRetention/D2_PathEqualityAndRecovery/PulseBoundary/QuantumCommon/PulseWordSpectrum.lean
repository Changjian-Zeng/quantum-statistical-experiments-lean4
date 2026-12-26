import QuantumCommon.PulseWord

noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {J : Type} [Fintype J] [DecidableEq J]

theorem pulse_spectral_filter (e : Matrix J J ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ)
    (g : J → ℂ) (A : Subalgebra ℂ (Matrix J J ℂ)) (ha : e (diagonal g) ∈ A)
    (i : J) (s : Finset J) :
    ∃ f : J → ℂ, e (diagonal f) ∈ A ∧
      (∀ j, g j = g i → f j = 1) ∧ (∀ j ∈ s, g j ≠ g i → f j = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, ?_, fun _ _ => rfl, by simp⟩
    rw [diagonal_one, map_one]
    exact A.one_mem
  | @insert j s _ ih =>
    obtain ⟨f,hf,he,hz⟩ := ih
    by_cases hg : g j = g i
    · refine ⟨f,hf,he,?_⟩
      intro l hl hne
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact False.elim (hne hg)
      exact hz l hl hne
    let z := (g i - g j)⁻¹
    have he₁ : e (diagonal (fun _ => g j)) ∈ A := by
      have heq : diagonal (fun _ : J => g j) = (g j) • (1 : Matrix J J ℂ) := by
        rw [← diagonal_one, ← diagonal_smul]
        congr 1
        funext x
        exact (mul_one (g j)).symm
      rw [heq, map_smul]
      exact A.smul_mem (by simp) _
    refine ⟨fun l => z * ((g l - g j) * f l),?_,?_,?_⟩
    · have hr := A.smul_mem (A.mul_mem (A.sub_mem ha he₁) hf) z
      rw [← map_sub, ← map_mul, ← map_smul, diagonal_sub, diagonal_mul_diagonal,
        ← diagonal_smul] at hr
      exact hr
    · intro l hl
      dsimp only
      rw [hl, he l hl, mul_one]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hg))
    · intro l hl hne
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp
      dsimp only
      rw [hz l hl hne, mul_zero, mul_zero]

end QuantumCommon
