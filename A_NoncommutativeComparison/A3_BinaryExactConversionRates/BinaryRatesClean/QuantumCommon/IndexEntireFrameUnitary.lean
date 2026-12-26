import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import QuantumCommon.Pairs
import Diag

/-! A single orthonormal basis for commuting faithful experiments. -/
namespace QuantumCommon
open QCert Matrix Module.End
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I τ : Type} [Fintype I] [DecidableEq I] {X : τ → Sq I}

/-- Joint spectral decomposition retaining the original ambient index. -/
theorem index_joint_unitary (hx : ∀ j, (X j).IsHermitian)
    (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ (U : Sq I) (d : τ → I → ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ j, X j = U * diagonal (d j) * Uᴴ := by
  classical
  let T : τ → Module.End ℂ (EuclideanSpace ℂ I) := fun j => (X j).toEuclideanLin
  have ht : ∀ j, (T j).IsSymmetric := fun j => isSymmetric_toEuclideanLin_iff.mpr (hx j)
  have hm : ∀ i j, Commute (T i) (T j) :=
    fun i j => (hc i j).map (Matrix.toLpLinAlgEquiv 2)
  let E := fun a : τ → ℂ => ⨅ i, eigenspace (T i) (a i)
  have hall : iSup E = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht (fun i j _ => hm i j)
  have hcpt : IsCompactElement (⊤ : Submodule ℂ (EuclideanSpace ℂ I)) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s, hs'⟩ := hcpt.exists_finset_of_le_iSup E hall.ge
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp
    (Subtype.val_injective (p := fun a => a ∈ s))
  have hs : DirectSum.IsInternal (fun a : s => E a.val) := by
    apply ho.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff]
    exact top_unique (hs'.trans (iSup₂_le fun a ha => le_iSup (fun z : s => E z.val) ⟨a, ha⟩))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ I) = Fintype.card I := finrank_euclideanSpace
  let e := Fintype.equivFin I
  let b := (hs.subordinateOrthonormalBasis hn ho).reindex e.symm
  let d : τ → I → ℂ := fun j i => hs.subordinateOrthonormalBasisIndex hn (e i) ho |>.val j
  have hd (j : τ) (i : I) : T j (b i) = d j i • b i := by
    apply mem_eigenspace_iff.mp
    have h := hs.subordinateOrthonormalBasis_subordinate hn (e i) ho
    simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact (Submodule.mem_iInf _).mp h j
  let W : Matrix.unitaryGroup I ℂ :=
    ⟨(EuclideanSpace.basisFun I ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun I ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let U : Sq I := W
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self W
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self W
  refine ⟨U, d, hu, hv, fun j => ?_⟩
  have h : X j * U = U * diagonal (d j) := by
    ext k i
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrArg (fun v : EuclideanSpace ℂ I => v k) (hd j i)
  rw [← h, Matrix.mul_assoc, hv, Matrix.mul_one]

/-- All diagonal coefficients are strictly positive, including on repeated eigenspaces. -/
theorem index_joint_positive (hx : ∀ j, (X j).PosDef)
    (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ (U : Sq I) (p : τ → I → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ j i, 0 < p j i) ∧ ∀ j, X j = U * diagLaw (p j) * Uᴴ := by
  obtain ⟨U,d,hu,hv,h⟩ := index_joint_unitary (fun j => (hx j).1) hc
  have hU : IsUnit U := ⟨⟨U, Uᴴ, hv, hu⟩, rfl⟩
  have hp (j : τ) : (diagonal (d j)).PosDef := by
    apply hU.posDef_star_right_conjugate_iff.mp
    rw [Matrix.star_eq_conjTranspose, ← h j]
    exact hx j
  have hd (j : τ) (i : I) : 0 < (d j i).re ∧ 0 = (d j i).im :=
    Complex.pos_iff.mp (posDef_diagonal_iff.mp (hp j) i)
  refine ⟨U, fun j i => (d j i).re, hu, hv, fun j i => (hd j i).1, fun j => ?_⟩
  have he : (fun i => ((d j i).re : ℂ)) = d j := by
    funext i
    exact Complex.ext rfl (hd j i).2
  rw [diagLaw, he, ← h j]

end QuantumCommon
