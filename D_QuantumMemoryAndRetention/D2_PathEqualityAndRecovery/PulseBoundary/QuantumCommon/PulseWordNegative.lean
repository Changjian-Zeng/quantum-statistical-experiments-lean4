import QuantumCommon.PulseWordSpectrum
import QuantumCommon.PulseWordFaithful

noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

theorem pulse_psd {J : Type} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℂ} (hc : C.IsHermitian)
    {σ : Matrix J J ℂ} (hs : σ.PosDef)
    (A : Subalgebra ℂ (Matrix J J ℂ)) (ha : C ∈ A)
    (h : ∀ P ∈ A, 0 ≤ trace (C * (Pᴴ * P) * σ)) : C.PosSemidef := by
  apply hc.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let e := Unitary.conjStarAlgAut ℂ (Matrix J J ℂ) hc.eigenvectorUnitary
  let g : J → ℂ := fun j => hc.eigenvalues j
  have hg : C = e (diagonal g) := hc.spectral_theorem
  have ha' : e (diagonal g) ∈ A := hg ▸ ha
  obtain ⟨f,hf,he,hz⟩ := pulse_spectral_filter e g A ha' i Finset.univ
  have hf' (j : J) : f j = 1 ∨ f j = 0 := by
    by_cases hji : g j = g i
    · exact Or.inl (he j hji)
    exact Or.inr (hz j (Finset.mem_univ _) hji)
  let P := e (diagonal f)
  have hp : Pᴴ = P := by
    change star (e (diagonal f)) = e (diagonal f)
    rw [← map_star]
    congr 1
    change (diagonal f)ᴴ = diagonal f
    ext j l
    by_cases hjl : j = l
    · subst l
      rcases hf' j with hj | hj <;> simp [hj]
    simp [hjl,Ne.symm hjl]
  have hp' : P * P = P := by
    unfold P
    rw [← map_mul, diagonal_mul_diagonal]
    have heq : (fun j => f j * f j) = f := by
      funext j
      rcases hf' j with hj | hj <;> simp [hj]
    rw [heq]
  have hd : C * P = (g i) • P := by
    unfold P
    rw [hg, ← map_mul, ← map_smul, diagonal_mul_diagonal, ← diagonal_smul]
    have heq : (fun j => g j * f j) = g i • f := by
      funext j
      change g j * f j = g i * f j
      by_cases hji : g j = g i
      · rw [hji]
      rw [hz j (Finset.mem_univ _) hji, mul_zero, mul_zero]
    rw [heq]
  have ht : 0 < trace (P * σ) :=
    pulse_spectral_positive hc.eigenvectorUnitary f hf' (he i rfl) hs
  have hr := h P hf
  rw [hp, hp', hd, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hr
  have hv : 0 ≤ (g i * trace (P * σ)).re := hr.1
  have hu : 0 < (trace (P * σ)).re := ht.1
  change 0 ≤ hc.eigenvalues i
  change 0 ≤ ((hc.eigenvalues i : ℂ) * trace (P * σ)).re at hv
  rw [Complex.re_ofReal_mul] at hv
  exact nonneg_of_mul_nonneg_left hv hu

end QuantumCommon
