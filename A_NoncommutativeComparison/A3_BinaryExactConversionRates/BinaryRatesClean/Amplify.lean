import BlockSupply
noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J D O F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]

def amp (I : Type) [Fintype I] [DecidableEq I] (Φ : CPTPMap D O) :
    CPTPMap (I × D) (I × O) where
  krausLen := Φ.krausLen
  kraus := fun j => (1 : Sq I) ⊗ₖ Φ.kraus j
  trace_preserving := by
    simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
    have e : (∑ j, (1:Sq I) ⊗ₖ ((Φ.kraus j)ᴴ * Φ.kraus j)) =
        (1:Sq I) ⊗ₖ ∑ j, (Φ.kraus j)ᴴ * Φ.kraus j := by
      ext ⟨i,a⟩ ⟨k,b⟩ : 1
      simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]
    rw [e,Φ.trace_preserving,one_kronecker_one]

theorem amp_sum (Φ : CPTPMap D O) (T : Sq (I × D)) :
    (amp I Φ).apply T = ∑ j, ((1:Sq I) ⊗ₖ Φ.kraus j) * T * ((1:Sq I) ⊗ₖ Φ.kraus j)ᴴ :=
  rfl

theorem amp_conj (Φ : CPTPMap D O) (B : Sq I) (T : Sq (I × D)) :
    (amp I Φ).apply ((B ⊗ₖ (1:Sq D))*T*(B ⊗ₖ (1:Sq D))ᴴ) =
      (B ⊗ₖ (1:Sq O))*(amp I Φ).apply T*(B ⊗ₖ (1:Sq O))ᴴ := by
  rw [amp_sum,amp_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  let K := (1:Sq I) ⊗ₖ Φ.kraus j
  have e : K * (B ⊗ₖ (1:Sq D)) = (B ⊗ₖ (1:Sq O)) * K := by
    simp only [K,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,conjTranspose_mul] at f
  change K * _ * Kᴴ = _ * (K * T * Kᴴ) * _
  rw [← Matrix.mul_assoc K,← Matrix.mul_assoc K,e]
  simp only [Matrix.mul_assoc,f]

theorem amp_apply (Φ : CPTPMap D O) (T : Sq (I × D)) (i j : I) (a b : O) :
    (amp I Φ).apply T (i,a) (j,b) = Φ.apply (T.submatrix (Prod.mk i) (Prod.mk j)) a b := by
  rw [amp_sum,CPTPMap.apply,CPMap.apply,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [conjTranspose_kronecker,conjTranspose_one]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem amp_block (Φ : CPTPMap D O) (T : Sq (I × D)) (i j : I) :
    ((amp I Φ).apply T).submatrix (Prod.mk i) (Prod.mk j) =
      Φ.apply (T.submatrix (Prod.mk i) (Prod.mk j)) := by
  ext a b : 1
  exact amp_apply Φ T i j a b

theorem amp_comp (I : Type) [Fintype I] [DecidableEq I]
    (Ψ : CPTPMap O F) (Φ : CPTPMap D O) (T : Sq (I × D)) :
    (amp I (Ψ.comp Φ)).apply T = (amp I Ψ).apply ((amp I Φ).apply T) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [amp_apply,amp_apply,CPTPMap.comp_apply,amp_block]

theorem amp_assoc (Φ : CPTPMap D O) (T : Sq (I × J × D)) :
    (amp (I × J) Φ).apply (T.submatrix (Equiv.prodAssoc I J D) (Equiv.prodAssoc I J D)) =
      ((amp I (amp J Φ)).apply T).submatrix (Equiv.prodAssoc I J O) (Equiv.prodAssoc I J O) := by
  ext ⟨⟨i,k⟩,a⟩ ⟨⟨j,l⟩,b⟩ : 1
  rw [amp_apply,Matrix.submatrix_apply,Equiv.prodAssoc_apply,Equiv.prodAssoc_apply,
    amp_apply,amp_apply]
  rfl

theorem amp_kron (Φ : CPTPMap D O) (B : Sq I) (T : Sq D) :
    (amp I Φ).apply (B ⊗ₖ T) = B ⊗ₖ Φ.apply T := by
  rw [amp_sum,CPTPMap.apply,CPMap.apply]
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]
  ext ⟨i,a⟩ ⟨k,b⟩ : 1
  simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]

theorem amp_relabel {D' O' : Type} [Fintype D'] [DecidableEq D']
    [Fintype O'] [DecidableEq O'] (I : Type) [Fintype I] [DecidableEq I]
    (e : D' ≃ D) (f : O' ≃ O) (Φ : CPTPMap D O) (T : Sq (I × D')) :
    (amp I (relabel e f Φ)).apply T =
      (relabel (Equiv.prodCongr (Equiv.refl I) e)
        (Equiv.prodCongr (Equiv.refl I) f) (amp I Φ)).apply T := by
  rfl

theorem amp_id (D : Type) [Fintype D] [DecidableEq D] (T : Sq (I × D)) :
    (amp I (CPTPMap.id D)).apply T = T := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [amp_apply,CPTPMap.id_apply]
  rfl

end JointGrid
#print axioms JointGrid.amp
#print axioms JointGrid.amp_sum
#print axioms JointGrid.amp_conj
#print axioms JointGrid.amp_apply
#print axioms JointGrid.amp_block
#print axioms JointGrid.amp_comp
#print axioms JointGrid.amp_assoc
#print axioms JointGrid.amp_kron
#print axioms JointGrid.amp_relabel
#print axioms JointGrid.amp_id
