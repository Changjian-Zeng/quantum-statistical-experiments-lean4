import NestStrictMonoidCore
import QuantumCommon.FcPowerCost

noncomputable section
namespace NestTensor
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

theorem pack_eq (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    pack hx = pack hy ↔ Exact X Y ∧ Exact Y X :=
  place_eq

theorem pack_move (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : I ≃ J) (p : ∀ i, (Y i).submatrix e e = X i) : pack hx = pack hy :=
  place_eq.mpr (reindex (x:=⟨I,X,hx⟩) (y:=⟨J,Y,hy⟩) e p)

theorem power_empty (hx : ∀ i, IsQuantumState (X i)) : pack (fcBlock_state hx 0) = 0 := by
  have e : (Fin 0 → I) ≃ Unit := Equiv.ofUnique _ _
  let u : Fin 2 → Sq Unit := fun _ => 1
  have h : ∀ i, IsQuantumState (u i) := fun _ => ⟨Matrix.PosSemidef.one,by simp [u]⟩
  change pack (fcBlock_state hx 0) = pack h
  apply pack_move _ _ e
  intro i
  change (1:Sq Unit).submatrix e e = tensorPowerMat (X i) 0
  ext a b : 1
  simp [tensorPowerMat_apply]

theorem power_single (hx : ∀ i, IsQuantumState (X i)) : pack (fcBlock_state hx 1) = pack hx := by
  let e : (Fin 1 → I) ≃ I := Equiv.funUnique _ _
  apply pack_move _ _ e
  intro i
  change (X i).submatrix e e = tensorPowerMat (X i) 1
  ext a b : 1
  rw [tensorPowerMat_apply,Fintype.prod_unique]
  rfl

theorem power (hx : ∀ i, IsQuantumState (X i)) (n : ℕ) :
    pack (fcBlock_state hx n) = n • pack hx := by
  induction n with
  | zero => rw [power_empty hx,zero_smul]
  | succ n ih =>
    rw [succ_nsmul,← ih,← power_single hx]
    have h := tensor (fcBlock_state hx n) (fcBlock_state hx 1)
    rw [← h]
    exact pack_move _ _ (splitWord I n 1) (fun i => (tensor_split (X i) n 1).symm)

theorem blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (n m : ℕ) : R (n • pack hx) (m • pack hy) ↔ plainBlocks X Y n m := by
  rw [← power hx,← power hy]
  exact exact_iff _ _

end NestTensor
#print axioms NestTensor.pack_eq
#print axioms NestTensor.pack_move
#print axioms NestTensor.power_empty
#print axioms NestTensor.power_single
#print axioms NestTensor.power
#print axioms NestTensor.blocks