import NobResetFix

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {L S C D : Type} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype C]
  [Fintype D] [DecidableEq D] {m k : ℕ}

def keepCol (e : S ≃ L × C) (c : C) : Matrix L S ℂ :=
  (1:Sq S).submatrix (fun x => e.symm (x,c)) id

omit [DecidableEq L] in
theorem keep_gram (e : S ≃ L × C) :
    ∑ c, (keepCol e c)ᴴ * keepCol e c = 1 := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,keepCol,submatrix_apply]
  change ∑ c, ∑ l, star ((1:Sq S) (e.symm (l,c)) x) * (1:Sq S) (e.symm (l,c)) y = (1:Sq S) x y
  rw [Finset.sum_comm,← Fintype.sum_prod_type (f := fun z : L × C =>
    star ((1:Sq S) (e.symm z) x) * (1:Sq S) (e.symm z) y)]
  rw [← e.sum_comp]
  simp [Matrix.one_apply,eq_comm]

omit [DecidableEq L] [Fintype C] in
theorem keep_legal (e : S ≃ L × C) (c : C) (P : Sq L) (B : Sq C) (T Q : Sq S)
    (hp : P * P = P) (ht : T = (P ⊗ₖ B).submatrix e e) (hq : T * Q = Q) :
    P * keepCol e c * Q = keepCol e c * Q := by
  have ha : keepCol e c * T = (P ⊗ₖ B).submatrix (fun x => (x,c)) e := by
    rw [ht]
    ext x y
    simp [Matrix.mul_apply,keepCol,Matrix.one_apply,ite_mul]
  have hb : P * (keepCol e c * T) = keepCol e c * T := by
    rw [ha]
    ext x y
    simp only [submatrix_apply,kroneckerMap_apply,Matrix.mul_apply,← mul_assoc,← Finset.sum_mul]
    change (P * P) x (e y).1 * B c (e y).2 = _
    rw [hp]
  calc
    _ = P * (keepCol e c * T) * Q := by simp only [Matrix.mul_assoc,hq]
    _ = _ := by rw [hb,Matrix.mul_assoc,hq]

omit [Fintype D] [DecidableEq D] in
theorem keep_split (s : Finset (Fin m)) (h : s.card ≤ k) :
    ∃ e : (Fin k → D) ≃ (s → D) × (Fin (k-s.card) → D), ∀ P : Sq D,
      Tens k P = (resetPow P ⊗ₖ Tens (k-s.card) P).submatrix e e := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  let f := s.equivFin.symm.arrowCongr (Equiv.refl D)
  let e := (splitWord D s.card l).trans (f.prodCongr (Equiv.refl (Fin l → D)))
  refine ⟨e,?_⟩
  intro P
  change tensorPowerMat P _ = _
  rw [tensor_split]
  ext x y
  simp only [submatrix_apply,kroneckerMap_apply,e,Equiv.trans_apply,Equiv.prodCongr_apply,
    Prod.map_fst,Prod.map_snd,Equiv.refl_apply]
  congr 1
  exact Fintype.prod_equiv s.equivFin.symm _ _ (fun j => by simp [f])

end NonorthogonalBalancing
