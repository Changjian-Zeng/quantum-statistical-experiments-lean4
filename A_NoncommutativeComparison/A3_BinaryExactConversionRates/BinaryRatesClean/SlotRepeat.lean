import CompleteStep

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker
set_option maxHeartbeats 1800000

def emptyAux (D J : Type) : ((Fin 0 → D) × J) ≃ J where
  toFun := Prod.snd
  invFun := fun j => (fun i => Fin.elim0 i,j)
  left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
  right_inv := fun _ => rfl

def exchangeAux (O I J : Type) : O × (I × J) ≃ I × (O × J) :=
  ((Equiv.prodAssoc O I J).symm.trans
    (Equiv.prodCongr (Equiv.prodComm O I) (Equiv.refl J))).trans (Equiv.prodAssoc I O J)

theorem empty_tensor {D J : Type} (X : Sq D) (Z : Sq J) :
    tensorPowerMat X 0 ⊗ₖ Z = Z.submatrix (emptyAux D J) (emptyAux D J) := by
  ext x y : 1
  rw [kronecker_apply,tensorPowerMat_apply,Fintype.prod_empty,one_mul]
  rfl

theorem exchange_tensor {O I J : Type} (Y : Sq O) (A : Sq I) (Z : Sq J) :
    (A ⊗ₖ (Y ⊗ₖ Z)).submatrix (exchangeAux O I J) (exchangeAux O I J) =
      Y ⊗ₖ (A ⊗ₖ Z) := by
  ext x y : 1
  exact mul_left_comm _ _ _

variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] {s t : ℝ}

def iterateAux (Φ : CPTPMap (D × J) (O × J)) :
    (n : ℕ) → CPTPMap ((Fin n → D) × J) ((Fin n → O) × J)
  | 0 => relabel (emptyAux D J) (emptyAux O J) (CPTPMap.id J)
  | n+1 =>
    (relabel (Equiv.refl _) (peel O J n) (amp O (iterateAux Φ n))).comp
      (relabel (rotate D J n) (exchangeAux O (Fin n → D) J) (amp (Fin n → D) Φ))

theorem repeat_full {Φ : CPTPMap (D × J) (O × J)} {X : Sq D} {Y : Sq O} {Z : Sq J}
    (a : Full Φ (X ⊗ₖ Z) (Y ⊗ₖ Z) s t) (hu : s < 1) (n : ℕ) :
    Full (iterateAux Φ n) (tensorPowerMat X n ⊗ₖ Z) (tensorPowerMat Y n ⊗ₖ Z) s (t*n) := by
  induction n with
  | zero =>
    rw [iterateAux,empty_tensor,empty_tensor,Nat.cast_zero,mul_zero]
    exact (full_self Z s).move hu (emptyAux D J) (emptyAux O J)
  | succ n ih =>
    have a₁ := (a.push hu (tensorPowerMat X n)).move hu
      (rotate D J n) (exchangeAux O (Fin n → D) J)
    rw [exchange_tensor] at a₁
    have a₂ := (ih.push hu Y).move hu (Equiv.refl _) (peel O J n)
    rw [iterateAux,rotate_tensor X,peel_tensor Y,Nat.cast_succ,mul_add,mul_one,add_comm _ t]
    exact a₁.trans a₂

end JointGrid
#print axioms JointGrid.emptyAux
#print axioms JointGrid.exchangeAux
#print axioms JointGrid.empty_tensor
#print axioms JointGrid.exchange_tensor
#print axioms JointGrid.iterateAux
#print axioms JointGrid.repeat_full