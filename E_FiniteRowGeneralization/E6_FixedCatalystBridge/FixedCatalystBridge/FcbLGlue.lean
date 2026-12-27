import FcbLFibers

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J R S : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]

omit [DecidableEq R] [DecidableEq S] [Fintype R] in
theorem glue_gram (V : Matrix R I ℂ) (U : Matrix S J ℂ) (hu : Uᴴ * U = 1)
    (Φ : CPTPMap I J) :
    ∑ t, (U * (Φ.kraus t * Vᴴ))ᴴ * (U * (Φ.kraus t * Vᴴ)) = V * Vᴴ := by
  have push (A : Matrix J R ℂ) : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
  simp only [push, kraus_gram, conjTranspose_conjTranspose]

omit [DecidableEq R] [DecidableEq S] [Fintype S] in
theorem glue_action (V : Matrix R I ℂ) (U : Matrix S J ℂ) (Φ : CPTPMap I J) (M : Sq R) :
    ∑ t, (U * (Φ.kraus t * Vᴴ)) * M * (U * (Φ.kraus t * Vᴴ))ᴴ =
      U * Φ.apply (Vᴴ * M * V) * Uᴴ := by
  simp only [CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem glue_channels {J : Type} [Fintype J] {D E : J → Type}
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)] [∀ j, DecidableEq (D j)] [∀ j, DecidableEq (E j)]
    (V : ∀ j, Matrix R (D j) ℂ) (U : ∀ j, Matrix S (E j) ℂ)
    (hv : ∑ j, V j * (V j)ᴴ = 1) (hu : ∀ j, (U j)ᴴ * U j = 1)
    (Φ : ∀ j, CPTPMap (D j) (E j)) :
    ∃ Ψ : CPTPMap R S, ∀ M, Ψ.apply M = ∑ j, U j * (Φ j).apply ((V j)ᴴ * M * V j) * (U j)ᴴ := by
  let L := Σ j, Fin (Φ j).krausLen
  let e := Fintype.equivFin L
  let W : L → Matrix S R ℂ := fun z =>
    U z.1 * ((Φ z.1).kraus z.2 * (V z.1)ᴴ)
  have tp : ∑ k, (W (e.symm k))ᴴ * W (e.symm k) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    exact Eq.trans (Finset.sum_congr rfl (fun j _ => glue_gram (V j) (U j) (hu j) (Φ j))) hv
  let Ψ : CPTPMap R S :=
    { krausLen := Fintype.card L
      kraus := fun k => W (e.symm k)
      trace_preserving := tp }
  refine ⟨Ψ, fun M => ?_⟩
  change ∑ k, W (e.symm k) * M * (W (e.symm k))ᴴ = _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun j _ => glue_action (V j) (U j) (Φ j) M)

theorem apply_scale (Φ : CPTPMap I J) (c : ℂ) (M : Sq I) :
    Φ.apply (c • M) = c • Φ.apply M := by
  simp only [CPTPMap.apply, CPMap.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

end FixedCatalystBridge
