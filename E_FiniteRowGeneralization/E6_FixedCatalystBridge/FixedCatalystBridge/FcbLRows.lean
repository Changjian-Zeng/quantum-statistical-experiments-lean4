import FcbLCounts

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

abbrev Slot (I D H : Type) (n m : ℕ) := ((Fin n → I) × (Fin m → D)) × H

def slotRow (X : T → Sq I) (Y : T → Sq D) (K : T → Sq H) (n m : ℕ) (i : T) :
    Sq (Slot I D H n m) := (tensorPowerMat (X i) n ⊗ₖ tensorPowerMat (Y i) m) ⊗ₖ K i

theorem relabel_pair (e : I ≃ D) (A : T → Sq I) (B : T → Sq D)
    (h : ∀ i, A i = (B i).submatrix e e) : Exact A B ∧ Exact B A := by
  constructor
  · refine ⟨relabel e (Equiv.refl D) (CPTPMap.id D), fun i => ?_⟩
    rw [h, relabel_apply, CPTPMap.id_apply]
    rfl
  · refine ⟨relabel (Equiv.refl D) e (CPTPMap.id D), fun i => ?_⟩
    rw [h]
    exact (relabel_apply (Equiv.refl D) e (CPTPMap.id D) (B i)).trans
      (congrArg (fun W : Sq D => W.submatrix e e) (CPTPMap.id_apply _))

theorem powers_pair (X : T → Sq I) (r k : ℕ) :
    Exact (fun i => tensorPowerMat (X i) (r+k))
      (fun i => tensorPowerMat (X i) r ⊗ₖ tensorPowerMat (X i) k) ∧
    Exact (fun i => tensorPowerMat (X i) r ⊗ₖ tensorPowerMat (X i) k)
      (fun i => tensorPowerMat (X i) (r+k)) :=
  relabel_pair (splitWord I r k) _ _ (fun i => tensor_split (X i) r k)

theorem append_first (X : T → Sq I) (Y : T → Sq D) (K : T → Sq H) (n j t : ℕ) :
    Exact (slotRow X Y K (n+j) t)
      (fun i => tensorPowerMat (X i) n ⊗ₖ slotRow X Y K j t i) ∧
    Exact (fun i => tensorPowerMat (X i) n ⊗ₖ slotRow X Y K j t i)
      (slotRow X Y K (n+j) t) := by
  let e : Slot I D H (n+j) t ≃ ((Fin n → I) × Slot I D H j t) :=
    { toFun := fun u => ((splitWord I n j u.1.1).1, ((splitWord I n j u.1.1).2, u.1.2), u.2)
      invFun := fun u => (((splitWord I n j).symm (u.1,u.2.1.1),u.2.1.2),u.2.2)
      left_inv := by intro u; simp
      right_inv := by intro u; simp }
  apply relabel_pair e
  intro i
  ext x y : 1
  simp only [slotRow, tensor_split, submatrix_apply, kroneckerMap_apply, e, Equiv.coe_fn_mk]
  ring

theorem append_second (X : T → Sq I) (Y : T → Sq D) (K : T → Sq H) (m j t : ℕ) :
    Exact (slotRow X Y K j (m+t))
      (fun i => tensorPowerMat (Y i) m ⊗ₖ slotRow X Y K j t i) ∧
    Exact (fun i => tensorPowerMat (Y i) m ⊗ₖ slotRow X Y K j t i)
      (slotRow X Y K j (m+t)) := by
  let e : Slot I D H j (m+t) ≃ ((Fin m → D) × Slot I D H j t) :=
    { toFun := fun u => ((splitWord D m t u.1.2).1, (u.1.1, (splitWord D m t u.1.2).2), u.2)
      invFun := fun u => ((u.2.1.1,(splitWord D m t).symm (u.1,u.2.1.2)),u.2.2)
      left_inv := by intro u; simp
      right_inv := by intro u; simp }
  apply relabel_pair e
  intro i
  ext x y : 1
  simp only [slotRow, tensor_split, submatrix_apply, kroneckerMap_apply, e, Equiv.coe_fn_mk]
  ring

end FixedCatalystBridge
