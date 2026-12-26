import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import QuantumSpectral.SlicePSD
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

private theorem joint_columns {I : Type} (T : I → Module.End ℂ (EuclideanSpace ℂ (Fin m)))
    (ht : ∀ i, (T i).IsSymmetric) (hc : Pairwise (Function.onFun Commute T)) :
    ∃ b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)),
      ∀ i j, ∃ z : ℂ, T i (b j) = z • b j := by
  classical
  let V (a : I → ℂ) := ⨅ i, Module.End.eigenspace (T i) (a i)
  have he : ⨆ a, V a = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht hc
  have hk : IsCompactElement (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin m))) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨F, hF⟩ := (isCompactElement_iff_exists_le_iSup_of_le_iSup _).mp hk _ V he.ge
  let W := fun a : ↥F => V a.val
  have hw : ⨆ a, W a = ⊤ := top_unique <| hF.trans <| Finset.sup_le fun a ha =>
    le_iSup W (⟨a,ha⟩ : ↥F)
  have orth := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp
    (f := fun a : ↥F => a.val) Subtype.val_injective
  have hi : DirectSum.IsInternal W := orth.isInternal_iff.mpr (by
    change (⨆ a, W a)ᗮ = ⊥
    rw [hw, Submodule.top_orthogonal_eq_bot])
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by simp
  refine ⟨hi.subordinateOrthonormalBasis hn orth, fun i j => ?_⟩
  have hj := hi.subordinateOrthonormalBasis_subordinate hn j orth
  let a := hi.subordinateOrthonormalBasisIndex hn j orth
  refine ⟨a.val i, Module.End.mem_eigenspace_iff.mp ?_⟩
  exact (iInf_le (fun k => Module.End.eigenspace (T k) (a.val k)) i : V a.val ≤ _) hj

theorem uniform_basis (hs : ∀ X ∈ S, X.PosSemidef)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) :
    ∃ U : Space m, Uᴴ * U = 1 ∧ ∀ X ∈ S, ∃ d : Fin m → ℝ, (∀ i, 0 ≤ d i) ∧
      X = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  classical
  let T := fun X : ↥S => toEuclideanLin X.val
  have ht : ∀ i, (T i).IsSymmetric :=
    fun X => isSymmetric_toEuclideanLin_iff.mpr (hs X X.property).isHermitian
  have hc : Pairwise (Function.onFun Commute T) := by
    intro X Y _
    change (T X).comp (T Y) = (T Y).comp (T X)
    exact (toLpLin_mul 2 2 2 X.val Y.val).symm.trans
      ((congrArg toEuclideanLin (cs X X.property Y Y.property)).trans (toLpLin_mul 2 2 2 _ _))
  obtain ⟨b,hb⟩ := joint_columns T ht hc
  let e := EuclideanSpace.basisFun (Fin m) ℂ
  let U := e.toBasis.toMatrix b.toBasis
  have hu : U ∈ unitaryGroup (Fin m) ℂ := e.toMatrix_orthonormalBasis_mem_unitary b
  have ul : Uᴴ * U = 1 := hu.1
  have ur : U * Uᴴ = 1 := hu.2
  refine ⟨U, ul, fun X hx => ?_⟩
  choose a ha using hb ⟨X,hx⟩
  have ea : X * U = U * diagonal a := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrArg (fun v : EuclideanSpace ℂ (Fin m) => v i) (ha j)
  have eq : Uᴴ * X * U = diagonal a := by
    rw [Matrix.mul_assoc, ea, ← Matrix.mul_assoc, ul, Matrix.one_mul]
  have pos := (hs X hx).conjTranspose_mul_mul_same U
  rw [eq] at pos
  have pa (i : Fin m) : 0 ≤ a i := by simpa using pos.diag_nonneg (i := i)
  refine ⟨fun i => (a i).re, fun i => (Complex.nonneg_iff.mp (pa i)).1, ?_⟩
  have hp : (fun i => ((a i).re : ℂ)) = a := by
    funext i
    exact Complex.ext rfl (Complex.nonneg_iff.mp (pa i)).2
  rw [hp, ← ea, Matrix.mul_assoc, ur, Matrix.mul_one]

end QuantumSpectral

#print axioms QuantumSpectral.uniform_basis
