import NcFloorRange
import NcCostTensor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

abbrev FloorIndex (m : ℕ) (D R : Type) := (Fin m → D × D) × R

def floorPair (m : ℕ) (D R : Type) :
    FloorIndex m D R ≃ Space m D R × Space m D Unit where
  toFun x := ((fun i => (x.1 i).1,x.2),(fun i => (x.1 i).2,()))
  invFun x := (fun i => (x.1.1 i,x.2.1 i),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

scoped notation "FloorSlot" => (fun {D : Type} [DecidableEq D] (T : Sq D →ₗ[ℂ] Sq D) =>
  Matrix.of fun x y : D × D => T (Matrix.single (Prod.fst y) (Prod.snd y) 1)
    (Prod.fst x) (Prod.snd x))
scoped notation "SlotChoi" => (fun {D : Type} (M : Sq (D × D)) =>
  Matrix.of fun x y : D × D => M (Prod.snd x,Prod.snd y) (Prod.fst x,Prod.fst y))
scoped notation "FloorChoi" => (fun {m : ℕ} {D R : Type} (T : Super m D R Unit) =>
  Matrix.of fun x y : FloorIndex m D R =>
    T ((fun i => (Prod.snd (Prod.fst x i),Prod.snd (Prod.fst y i))),(),())
      ((fun i => (Prod.fst (Prod.fst x i),Prod.fst (Prod.fst y i))),Prod.snd x,Prod.snd y))
scoped notation "FloorTensor" => (fun {m : ℕ} {D R : Type} (F : Fin m → Sq D) (B : Sq R) =>
  Matrix.of fun x y : (Fin m → D) × R =>
    B (Prod.snd x) (Prod.snd y) * ∏ i, F i (Prod.fst x i) (Prod.fst y i))
scoped notation "FloorSuper" => (fun (m : ℕ) (U Q R : Type) [DecidableEq U] [DecidableEq Q]
    [DecidableEq R] [Fintype U] [Fintype Q] (γ : ℝ) =>
  SuperTensor (fun _ : Fin m => FloorSlot (FloorMap U Q γ))
    (Matrix.of fun _ : Unit × Unit => fun y : R × R => (1 : Sq R) (Prod.fst y) (Prod.snd y)))

variable {D R : Type} {m : ℕ}

theorem floor_slot_choi [DecidableEq D] (T : Sq D →ₗ[ℂ] Sq D) :
    SlotChoi (FloorSlot T) = choiOnPairs T := rfl

theorem floor_shuffle [DecidableEq D] [DecidableEq R]
    (T : Sq (Space m D R) →ₗ[ℂ] Sq (Space m D Unit)) :
    FloorChoi (SuperMat m D R Unit T) =
      (choiOnPairs T).submatrix (floorPair m D R) (floorPair m D R) := rfl

theorem floor_shuffle_tensor (F : Fin m → Sq (D × D)) (M : Matrix (Unit × Unit) (R × R) ℂ) :
    FloorChoi (SuperTensor F M) = FloorTensor (fun i => SlotChoi (F i))
      (Matrix.of fun a b => M ((),()) (a,b)) := rfl

theorem floor_tensor_const (A : Sq D) (B : Sq R) (m : ℕ) :
    FloorTensor (fun _ : Fin m => A) B = tensorPowerMat A m ⊗ₖ B := by
  ext x y
  simp only [Matrix.of_apply,kroneckerMap_apply,tensorPowerMat_apply,mul_comm]

theorem floor_power (m : ℕ) (U Q R : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R] (γ : ℝ) :
    FloorChoi (FloorSuper m U Q R γ) =
      tensorPowerMat (choiOnPairs (FloorMap U Q γ)) m ⊗ₖ (1:Sq R) := by
  rw [floor_shuffle_tensor,floor_tensor_const]
  rfl

end NoncommutingTargetRates
