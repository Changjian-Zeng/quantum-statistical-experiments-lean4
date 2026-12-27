import NxHighBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}

theorem high_reindex (F : CPMap I D) (e : J ≃ I) :
    ∃ G : CPMap J D, G.krausSum = F.krausSum.submatrix e e ∧
      ∀ k, ∃ j, G.kraus k = (F.kraus j).submatrix id e := by
  refine ⟨⟨F.krausLen,fun k => (F.kraus k).submatrix id e⟩,?_,fun k => ⟨k,rfl⟩⟩
  change ∑ k, ((F.kraus k).submatrix id e)ᴴ * (F.kraus k).submatrix id e =
    (∑ k, (F.kraus k)ᴴ * F.kraus k).submatrix e e
  simp only [conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  ext x y
  simp only [Matrix.sum_apply,submatrix_apply]

omit [Fintype I] [DecidableEq I] in
theorem high_unit (X : Sq I) :
    X ⊗ₖ (1:Sq Unit) = X.submatrix (Equiv.prodUnique I Unit) (Equiv.prodUnique I Unit) := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp

local notation "Y" => Fin n → D
 

theorem high_child (h : HighChild V n l g) (a : T) :
    ∃ W : CPTPMap (Y × Unit) Y, krausDegree g W.toCPMap ∧
    ∀ k i, i ≠ a → Tens n (V i) * W.kraus k * (RareProj (V i) n l ⊗ₖ (1:Sq Unit)) =
      W.kraus k * (RareProj (V i) n l ⊗ₖ (1:Sq Unit)) := by
  obtain ⟨F,hf,hp⟩ := h a
  let e := Equiv.prodUnique (Fin n → D) Unit
  obtain ⟨G,hG,hg⟩ := high_reindex F.toCPMap e
  have hr : G.krausSum = 1 := by
    rw [hG,show F.toCPMap.krausSum = 1 from F.trace_preserving,submatrix_one e e.injective]
  refine ⟨⟨G,hr⟩,?_,?_⟩
  · change krausDegree g G
    intro k u
    obtain ⟨j,hj⟩ := hg k
    rw [hj]
    exact hf j
  intro k i hi
  change Tens n (V i) * G.kraus k * _ = G.kraus k * _
  obtain ⟨j,hj⟩ := hg k
  rw [hj,high_unit,Matrix.mul_assoc,submatrix_mul_equiv]
  have hh := hp j i hi
  rw [Matrix.mul_assoc] at hh
  have hh' := congrArg (fun X : Sq Y => X.submatrix id e) hh
  dsimp only at hh'
  rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,submatrix_id_id] at hh'
  exact hh'

def high_pair (I J : Type) : I × J ≃ I × (J × Unit) × Unit where
  toFun p := (p.1,(p.2,()),())
  invFun p := (p.1,p.2.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem high_pair_apply (X : Sq I) (Z : Sq J) :
    (X ⊗ₖ ((Z ⊗ₖ (1:Sq Unit)) ⊗ₖ (1:Sq Unit))).submatrix (high_pair I J) (high_pair I J) =
      X ⊗ₖ Z := by
  ext x y
  simp [high_pair]

end NoncommutingTargetRates
