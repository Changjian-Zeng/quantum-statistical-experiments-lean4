import SymGram
import PiForms

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
set_option maxHeartbeats 1000000

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

def placeFiber (t : ↥(typeSet J n)) (j : J) :
    Fin (t.val j) ≃ {k : Fin n // reprWord t k = j} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype]
    exact congrFun (repr_type t).symm j)

def places (t : ↥(typeSet J n)) : (Σ j, Fin (t.val j)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (placeFiber t)).trans (Equiv.sigmaFiberEquiv (reprWord t))

theorem place_label (t : ↥(typeSet J n)) (j : J) (k : Fin (t.val j)) :
    reprWord t (places t ⟨j,k⟩) = j :=
  (placeFiber t j k).property

def unpack (D : Type) (t : ↥(typeSet J n)) :
    (Fin n → D) ≃ (∀ j, Fin (t.val j) → D) where
  toFun x j k := x (places t ⟨j,k⟩)
  invFun y i := Sigma.uncurry y ((places t).symm i)
  left_inv x := by
    funext i
    simp [Sigma.uncurry]
  right_inv y := by
    funext j k
    simp only [Equiv.symm_apply_apply]
    rfl

theorem unpack_apply {D : Type} (t : ↥(typeSet J n)) (x : Fin n → D) (j : J)
    (k : Fin (t.val j)) : unpack D t x j k = x (places t ⟨j,k⟩) := rfl

theorem unpack_count {D : Type} [DecidableEq D] (t : ↥(typeSet J n)) (x : Fin n → D) (d : D) :
    wordType x d = ∑ j, wordType (unpack D t x j) d := by
  have e := (places t).sum_comp (fun k => if x k = d then (1:ℕ) else 0)
  rw [Fintype.sum_sigma] at e
  simpa [wordType,unpack_apply] using! e.symm

theorem split_mixed {D : Type} (G : J → Sq D) (t : ↥(typeSet J n)) :
    mixedGram G (reprWord t) =
      (piMat (fun j => tensorPowerMat (G j) (t.val j))).submatrix (unpack D t) (unpack D t) := by
  ext x y : 1
  have e := (places t).prod_comp (fun k => G (reprWord t k) (x k) (y k))
  rw [Fintype.prod_sigma] at e
  simpa only [mixedGram,Matrix.of_apply,Matrix.submatrix_apply,piMat_apply,tensorPowerMat_apply,
    unpack_apply,place_label] using! e.symm

end CongruentForms
#print axioms CongruentForms.placeFiber
#print axioms CongruentForms.places
#print axioms CongruentForms.place_label
#print axioms CongruentForms.unpack
#print axioms CongruentForms.unpack_apply
#print axioms CongruentForms.unpack_count
#print axioms CongruentForms.split_mixed