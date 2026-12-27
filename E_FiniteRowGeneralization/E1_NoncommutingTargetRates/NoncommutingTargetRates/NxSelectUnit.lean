import NxSelectCoherent

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped Kronecker
variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

scoped notation "SelectUnit" => (fun {W R : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] (F : CPTPMap W R) =>
  relabel (Equiv.prodUnique W Unit) (Equiv.refl R) F)

theorem select_unit_apply (F : CPTPMap W R) (A : Sq W) :
    (SelectUnit F).apply (A ⊗ₖ (1:Sq Unit)) = F.apply A := by
  let e := Equiv.prodUnique W Unit
  have he : A ⊗ₖ (1:Sq Unit) = A.submatrix e e := by
    ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
    rw [kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
    rfl
  rw [he]
  exact relabel_apply e (Equiv.refl R) F A

theorem select_unit_exact (F : CPTPMap W R) (P : Sq W) (B : Matrix R W ℂ)
    (h : 0 < F.krausLen) (h0 : F.kraus ⟨0,h⟩ * P = B)
    (ht : ∀ k, k.val ≠ 0 → F.kraus k * P = 0) (A : Sq W) :
    (SelectUnit F).apply ((P * A * Pᴴ) ⊗ₖ (1:Sq Unit)) = B * A * Bᴴ := by
  rw [select_unit_apply,CPTPMap.apply,CPMap.apply]
  have he (K : Matrix R W ℂ) : K * (P * A * Pᴴ) * Kᴴ = K * P * A * (K * P)ᴴ := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [sum_eq_single ⟨0,h⟩]
  · rw [he,h0]
  · intro k _ hk
    rw [he,ht k (fun e => hk (Fin.ext e)),Matrix.zero_mul,Matrix.zero_mul]
  simp

omit [DecidableEq W] in
theorem select_unit_left (K : Matrix (W × R) W ℂ) (V P : Sq W)
    (h : ∀ o, V * K.submatrix (fun x => (x,o)) id * P =
      K.submatrix (fun x => (x,o)) id * P) :
    (V ⊗ₖ (1:Sq R)) * K * P = K * P := by
  ext ⟨x,o⟩ y
  have hh := congrArg (fun X : Sq W => X x y) (h o)
  simpa only [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    submatrix_apply,id_eq,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq,
    mem_univ,ite_true] using hh

omit [Fintype R] [DecidableEq R] [DecidableEq W] in
theorem select_unit_right (K : Matrix R W ℂ) (P : Sq W) :
    K.submatrix id (Prod.fst : W × Unit → W) * (P ⊗ₖ (1:Sq Unit)) =
      (K * P).submatrix id Prod.fst := by
  ext x ⟨y,⟨⟩⟩
  simp only [Matrix.mul_apply,submatrix_apply,id_eq,Fintype.sum_prod_type,Fintype.sum_unique,
    kroneckerMap_apply,Matrix.one_apply_eq,mul_one]

theorem select_unit_safe (F : CPTPMap W (W × R)) (V P : Sq W)
    (h : ∀ k o, V * (F.kraus k).submatrix (fun x => (x,o)) id * P =
      (F.kraus k).submatrix (fun x => (x,o)) id * P) (k : Fin (SelectUnit F).krausLen) :
    (V ⊗ₖ (1:Sq R)) * (SelectUnit F).kraus k * (P ⊗ₖ (1:Sq Unit)) =
      (SelectUnit F).kraus k * (P ⊗ₖ (1:Sq Unit)) := by
  let T := V ⊗ₖ (1:Sq R)
  change T * (F.kraus k).submatrix id Prod.fst * (P ⊗ₖ (1:Sq Unit)) =
    (F.kraus k).submatrix id Prod.fst * (P ⊗ₖ (1:Sq Unit))
  rw [Matrix.mul_assoc,select_unit_right]
  have hh := select_unit_left (F.kraus k) V P (h k)
  rw [Matrix.mul_assoc] at hh
  ext x y
  exact congrArg (fun A : Matrix (W × R) W ℂ => A x y.1) hh

end NoncommutingTargetRates
