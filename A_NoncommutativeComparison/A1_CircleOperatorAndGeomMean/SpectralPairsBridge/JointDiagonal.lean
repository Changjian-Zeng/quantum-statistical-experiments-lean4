import SmallGerm
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
noncomputable section
namespace SpectralPairs
open Matrix Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
abbrev JointSpace (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

set_option maxHeartbeats 600000 in
omit [DecidableEq ι] in
theorem paired_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (hn : finrank ℂ E = Fintype.card ι) {T : Fin h → Module.End ℂ E}
    (sym : ∀ i, (T i).IsSymmetric) (com : ∀ i j, Commute (T i) (T j)) :
    ∃ b : OrthonormalBasis ι ℂ E, ∀ i j, ∃ z : ℂ, T i (b j) = z • b j := by
  classical
  let J := {χ : Fin h → ℂ // ∀ i, (T i).HasEigenvalue (χ i)}
  let V : J → Submodule ℂ E := fun χ => ⨅ i, (T i).eigenspace (χ.val i)
  let fin (i : Fin h) : Fintype {z : ℂ // (T i).HasEigenvalue z} :=
    (T i).finite_hasEigenvalue.fintype
  let emb : J → (∀ i, {z : ℂ // (T i).HasEigenvalue z}) :=
    fun χ i => ⟨χ.val i,χ.property i⟩
  have inj : Function.Injective emb := by
    intro a b e
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  let _ : Fintype J := Fintype.ofInjective emb inj
  have orth : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    intro x y ne
    exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces sym
      (show x.val ≠ y.val from fun e => ne (Subtype.ext e))
  have all : iSup V = ⊤ := by
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute sym (fun i j _ => com i j)]
    refine iSup_le fun χ x hx => ?_
    by_cases hz : x = 0
    · rw [hz]
      exact Submodule.zero_mem _
    have ok : ∀ i, (T i).HasEigenvalue (χ i) := fun i =>
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨(Submodule.mem_iInf (fun j => (T j).eigenspace (χ j))).mp hx i,hz⟩
    exact (le_iSup V (⟨χ,ok⟩ : J)) hx
  have joint : DirectSum.IsInternal V := orth.isInternal_iff.mpr (by rw [all]; simp)
  let b := joint.subordinateOrthonormalBasis hn orth
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨b.reindex e,fun i j => ?_⟩
  let χ := joint.subordinateOrthonormalBasisIndex hn (e.symm j) orth
  have hm : b (e.symm j) ∈ V χ :=
    joint.subordinateOrthonormalBasis_subordinate hn (e.symm j) orth
  refine ⟨χ.val i, ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.mp
    ((Submodule.mem_iInf (fun r => (T r).eigenspace (χ.val r))).mp hm i)

theorem basis_component {A : Matrix ι ι ℂ} {v : JointSpace ι} {z : ℂ}
    (e : toEuclideanLin A v = z • v) (i : ι) :
    (∑ r, A i r * v r) = z * v i := by
  change toLpLin 2 2 A v = z • v at e
  rw [toLpLin_apply] at e
  exact congrArg (fun x : JointSpace ι => x i) e

set_option maxHeartbeats 3400000 in
theorem matrix_paired_basis {X : Fin h → Matrix ι ι ℂ}
    (herm : ∀ i, (X i).IsHermitian) (comm : ∀ i j, Commute (X i) (X j)) :
    ∃ b : OrthonormalBasis ι ℂ (JointSpace ι), ∀ i j, ∃ z : ℂ, toEuclideanLin (X i) (b j) = z • b j := by
  let T := fun i => Matrix.toEuclideanLin (X i)
  have sym : ∀ i, (T i).IsSymmetric := fun i => isSymmetric_toEuclideanLin_iff.mpr (herm i)
  have com (i j) : Commute (T i) (T j) := by
    change (toLpLin 2 2 (X i)) ∘ₗ (toLpLin 2 2 (X j)) =
      (toLpLin 2 2 (X j)) ∘ₗ (toLpLin 2 2 (X i))
    rw [← toLpLin_mul, ← toLpLin_mul, (comm i j).eq]
  exact paired_basis (E := JointSpace ι) (ι := ι) (T := T) finrank_euclideanSpace sym com

def pairedColumns (b : OrthonormalBasis ι ℂ (JointSpace ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j => b j i

theorem pairedColumns_unitary (b : OrthonormalBasis ι ℂ (JointSpace ι)) : pairedColumns b ∈ unitaryGroup ι ℂ := by
  have e : pairedColumns b = (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis := by
    ext i j
    rfl
  rw [e]
  exact (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b

theorem paired_unitary {X : Fin h → Matrix ι ι ℂ}
    (herm : ∀ i, (X i).IsHermitian) (comm : ∀ i j, Commute (X i) (X j)) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, ∃ z : ι → ℂ, X i * U = U * diagonal z := by
  obtain ⟨b,hb⟩ := matrix_paired_basis herm comm
  let U := pairedColumns b
  have un := pairedColumns_unitary b
  refine ⟨U,un.1,un.2,fun i => ?_⟩
  choose z hz using hb i
  refine ⟨z,?_⟩
  ext r j
  rw [mul_diagonal, mul_comm (U r j)]
  rw [Matrix.mul_apply]
  exact basis_component (A := X i) (v := b j) (hz j) r

end SpectralPairs
