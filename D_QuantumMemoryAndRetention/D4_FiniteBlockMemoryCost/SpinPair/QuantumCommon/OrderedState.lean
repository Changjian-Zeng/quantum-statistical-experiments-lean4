import QuantumCommon.PairData
import QuantumCommon.TriangleInverse

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem spectral_state_unit (U : Matrix (Fin d) (Fin d) ℂ)
    (hu : Uᴴ * U = 1) (i : Fin d) : ∑ t, ‖U t i‖ ^ 2 = 1 := by
  have he : star (Uᵀ i) ⬝ᵥ Uᵀ i = 1 := by
    change (Uᴴ * U) i i = 1
    rw [hu,Matrix.one_apply_eq]
  rw [star_dotProduct_self_eq_sum_norm_sq] at he
  exact_mod_cast he

theorem spectral_state_diag (U : Matrix (Fin d) (Fin d) ℂ) (p : Fin d → ℝ) :
    spectralState (fun i t => U t i) p =
      U * diagonal (fun i => (p i : ℂ)) * Uᴴ := by
  ext t v
  simp only [spectralState,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecProj_apply,
    Matrix.mul_apply (M := U * _),Matrix.mul_diagonal,conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The spectral resolution retains all zero eigenvalues. -/
theorem ordered_state {P : Matrix (Fin d) (Fin d) ℂ} (hp : P.PosSemidef) :
    ∃ (x : Fin d → Fin d → ℂ) (p : Fin d → ℝ),
      (∑ i, vecProj (x i)) = 1 ∧ (∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) ∧
      (∀ i, 0 ≤ p i) ∧ Antitone p ∧ spectralState x p = P := by
  let U := hp.isHermitian.eigenvectorUnitary.val
  let f : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let r := f.trans e
  let p := hp.isHermitian.eigenvalues
  have hU : U * Uᴴ = 1 := hp.isHermitian.eigenvectorUnitary.property.2
  have hP : P = U * diagonal (fun i => (p i : ℂ)) * Uᴴ := hp.isHermitian.spectral_theorem
  refine ⟨fun i t => U t (r i),fun i => p (r i),?_,?_,fun i => hp.eigenvalues_nonneg (r i),?_,?_⟩
  · change ∑ i, vecProj (Uᵀ (r i)) = _
    rw [Equiv.sum_comp r (fun j => vecProj (Uᵀ j))]
    exact (triangle_columns (fun i t => U t i)).symm.trans hU
  · exact fun i => spectral_state_unit U hp.isHermitian.eigenvectorUnitary.property.1 (r i)
  · have hh (i : Fin d) : p (r i) = hp.isHermitian.eigenvalues₀ (f i) :=
      congrArg hp.isHermitian.eigenvalues₀ (e.symm_apply_apply (f i))
    intro i j hij
    change p (r j) ≤ p (r i)
    rw [hh,hh]
    exact hp.isHermitian.eigenvalues₀_antitone
      ((Fin.castOrderIso (Fintype.card_fin d).symm).monotone hij)
  · unfold spectralState
    rw [Equiv.sum_comp r (fun i => (p i : ℂ) • vecProj (fun t => U t i))]
    exact (spectral_state_diag U p).trans hP.symm

end QuantumCommon
