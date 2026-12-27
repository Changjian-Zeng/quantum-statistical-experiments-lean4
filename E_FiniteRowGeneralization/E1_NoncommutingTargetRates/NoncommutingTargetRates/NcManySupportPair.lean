import NcAction
import NcFloorAtom

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m : ℕ} {U Q D I O : Type}

def manyPair (m : ℕ) (D I O : Type) :
    FloorIndex m D (I × O) ≃ Space m D I × Space m D O where
  toFun x := ((fun i => (x.1 i).1,x.2.1),(fun i => (x.1 i).2,x.2.2))
  invFun x := (fun i => (x.1.1 i,x.2.1 i),x.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

scoped notation "ManySupport" => (fun (m : ℕ) (U Q I O : Type) [Fintype Q]
    [DecidableEq U] [DecidableEq Q] [DecidableEq I] [DecidableEq O] =>
  Matrix.submatrix (FloorSupport m U Q (I × O))
    (Equiv.symm (manyPair m (U ⊕ Q) I O)) (Equiv.symm (manyPair m (U ⊕ Q) I O)))

scoped notation "ManyChoi" => (fun {m : ℕ} {D I O : Type} (T : Super m D I O) =>
  Matrix.of fun x y : FloorIndex m D (I × O) =>
    T ((fun i => (Prod.snd (Prod.fst x i),Prod.snd (Prod.fst y i))),Prod.snd (Prod.snd x),
      Prod.snd (Prod.snd y))
      ((fun i => (Prod.fst (Prod.fst x i),Prod.fst (Prod.fst y i))),Prod.fst (Prod.snd x),
      Prod.fst (Prod.snd y)))

scoped notation "ManyChoiMap" => (fun (m : ℕ) (D I O : Type) =>
  (LinearMap.mk (AddHom.mk (fun T : Super m D I O => ManyChoi T) (fun _ _ => rfl))
    (fun _ _ => rfl) : Super m D I O →ₗ[ℂ] Sq (FloorIndex m D (I × O))))

theorem many_shuffle [DecidableEq D] [DecidableEq I]
    (T : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O)) :
    ManyChoi (SuperMat m D I O T) =
      (choiOnPairs T).submatrix (manyPair m D I O) (manyPair m D I O) := rfl

theorem many_shuffle_tensor (F : Fin m → Sq (D × D)) (M : Matrix (O × O) (I × I) ℂ) :
    ManyChoi (SuperTensor F M) = FloorTensor (fun i => SlotChoi (F i))
      (Matrix.of fun x y : I × O => M (x.2,y.2) (x.1,y.1)) := rfl

variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

omit [Fintype I] [Fintype O] [Fintype U] in
theorem many_adj : (ManySupport m U Q I O)ᴴ = ManySupport m U Q I O := by
  rw [conjTranspose_submatrix,floor_power_adj]

theorem many_idem : ManySupport m U Q I O * ManySupport m U Q I O =
    ManySupport m U Q I O := by
  rw [submatrix_mul_equiv,floor_power_idem]

omit [Fintype I] [Fintype O] [Fintype U] in
theorem many_support_pair :
    (ManySupport m U Q I O).submatrix (manyPair m (U ⊕ Q) I O) (manyPair m (U ⊕ Q) I O) =
      FloorSupport m U Q (I × O) := rfl

omit [Fintype I] [Fintype U] [Fintype O] [DecidableEq O] in
theorem many_unit_pair :
    (ManySupport m U Q I Unit).submatrix (floorPair m (U ⊕ Q) I) (floorPair m (U ⊕ Q) I) =
      FloorSupport m U Q I := by
  ext x y
  simp only [submatrix_apply,kroneckerMap_apply,Matrix.one_apply,manyPair,floorPair,
    Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Prod.mk.injEq,and_true]

theorem many_fixed_pair {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (H T : Sq B) (S C : Sq A) (h : H.submatrix e e = S)
    (t : T.submatrix e e = C) (hf : S * C = C ∧ C * S = C) :
    H * T = T ∧ T * H = T := by
  subst S C
  rw [submatrix_mul_equiv,submatrix_mul_equiv] at hf
  exact ⟨submatrix_injective e.surjective e.surjective hf.1,
    submatrix_injective e.surjective e.surjective hf.2⟩

end NoncommutingTargetRates
