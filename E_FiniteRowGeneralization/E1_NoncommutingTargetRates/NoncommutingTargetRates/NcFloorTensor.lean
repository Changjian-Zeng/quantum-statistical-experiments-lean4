import NcFloorShuffle
import QuantumCommon.IndexOrderTensor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {D R : Type} {m : ℕ}

theorem floor_tensor_mul [Fintype D] [Fintype R] (A B : Fin m → Sq D) (P Q : Sq R) :
    FloorTensor A P * FloorTensor B Q =
      FloorTensor (fun i => A i * B i) (P*Q) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum,sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [prod_mul_distrib]
  ring

theorem floor_tensor_star (A : Fin m → Sq D) (P : Sq R) :
    (FloorTensor A P)ᴴ = FloorTensor (fun i => (A i)ᴴ) Pᴴ := by
  ext x y
  simp [star_prod]

theorem floor_tensor_step (A : Fin (m+1) → Sq D) (P : Sq R) :
    let e := fun x : (Fin (m+1) → D) × R => (x.1 0,(fun i : Fin m => x.1 i.succ),x.2)
    FloorTensor A P =
      (A 0 ⊗ₖ FloorTensor (fun i : Fin m => A i.succ) P).submatrix e e := by
  ext x y
  simp only [Matrix.of_apply,submatrix_apply,kroneckerMap_apply,Fin.prod_univ_succ]
  ring

theorem floor_tensor_empty (A : Fin 0 → Sq D) (P : Sq R) :
    FloorTensor A P = P.submatrix Prod.snd Prod.snd := by
  ext x y
  simp

theorem floor_tensor_psd {A : Fin m → Sq D} {P : Sq R}
    (ha : ∀ i, (A i).PosSemidef) (hp : P.PosSemidef) :
    (FloorTensor A P).PosSemidef := by
  induction m with
  | zero => rw [floor_tensor_empty]; exact hp.submatrix _
  | succ m ih =>
    rw [floor_tensor_step]
    exact ((ha 0).kronecker (ih (fun i => ha i.succ))).submatrix _

theorem floor_submatrix_mono {A B : Sq D} (h : A ≤ B) (e : R → D) :
    A.submatrix e e ≤ B.submatrix e e := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).submatrix e
  rw [submatrix_sub] at hp
  exact sub_nonneg.mp hp.nonneg

theorem floor_tensor_mono {A B : Fin m → Sq D} {P Q : Sq R}
    (ha : ∀ i, (A i).PosSemidef) (hp : P.PosSemidef)
    (hab : ∀ i, A i ≤ B i) (hpq : P ≤ Q) :
    FloorTensor A P ≤ FloorTensor B Q := by
  induction m with
  | zero =>
    rw [floor_tensor_empty,floor_tensor_empty]
    exact floor_submatrix_mono hpq _
  | succ m ih =>
    have hu := ih (A := fun i : Fin m => A i.succ) (B := fun i : Fin m => B i.succ) (fun i => ha i.succ) (fun i => hab i.succ)
    have ht := indexOrder_kron_mono (ha 0) (floor_tensor_psd (fun i : Fin m => ha i.succ) hp)
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hab 0)))
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu))
    rw [floor_tensor_step,floor_tensor_step B]
    exact floor_submatrix_mono (sub_nonneg.mp ht.nonneg) _

end NoncommutingTargetRates
