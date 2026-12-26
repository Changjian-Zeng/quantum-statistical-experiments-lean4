import MeetPull

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [Fintype J]
    {P Q R : Sq I} {P' Q' R' : Sq J}

theorem CommonProj.reindex (h : CommonProj P Q R) (e : J ≃ I) :
    CommonProj (P.submatrix e e) (Q.submatrix e e) (R.submatrix e e) := by
  obtain ⟨hr, er, pr, qr, fix⟩ := h
  refine ⟨hr.submatrix e, by rw [submatrix_mul_equiv, er],
    by rw [submatrix_mul_equiv, pr], by rw [submatrix_mul_equiv, qr], ?_⟩
  intro v hp hq
  have iff_fix (A : Sq I) :
      A.submatrix e e *ᵥ v = v ↔ A *ᵥ (v ∘ e.symm) = v ∘ e.symm := by
    rw [Matrix.submatrix_mulVec_equiv]
    constructor
    · intro hf
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hf (e.symm i)
    · intro hf
      rw [hf]
      funext j
      simp
  exact (iff_fix R).mpr (fix _ ((iff_fix P).mp hp) ((iff_fix Q).mp hq))

/-- Both coordinates of a joint fixed vector are fixed on every slice. -/
theorem CommonProj.kron (h : CommonProj P Q R) (h' : CommonProj P' Q' R')
    (hp : P * P = P) (hq : Q * Q = Q) (hp' : P' * P' = P') (hq' : Q' * Q' = Q') :
    CommonProj (P ⊗ₖ P') (Q ⊗ₖ Q') (R ⊗ₖ R') := by
  classical
  obtain ⟨hr, er, pr, qr, fix⟩ := h
  obtain ⟨hr', er', pr', qr', fix'⟩ := h'
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_kronecker, hr.eq, hr'.eq],
    by rw [← mul_kronecker_mul, er, er'], by rw [← mul_kronecker_mul, pr, pr'],
    by rw [← mul_kronecker_mul, qr, qr'], ?_⟩
  intro v hv hw
  let L (A : Sq I) := A ⊗ₖ (1 : Sq J)
  let D (B : Sq J) := (1 : Sq I) ⊗ₖ B
  have left (A : Sq I) :
      L A *ᵥ v = v ↔ ∀ j, A *ᵥ (fun i => v (i,j)) = (fun i => v (i,j)) := by
    have row (i : I) (j : J) :
        (L A *ᵥ v) (i,j) = (A *ᵥ (fun k => v (k,j))) i := by
      simp [L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, mul_ite, ite_mul]
    constructor
    · intro h j
      funext i
      rw [← row, h]
    · intro h
      funext ⟨i,j⟩
      exact (row i j).trans (congrFun (h j) i)
  have right (B : Sq J) :
      D B *ᵥ v = v ↔ ∀ i, B *ᵥ (fun j => v (i,j)) = (fun j => v (i,j)) := by
    have col (i : I) (j : J) :
        (D B *ᵥ v) (i,j) = (B *ᵥ (fun k => v (i,k))) j := by
      simp only [D, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp [kroneckerMap_apply, Matrix.one_apply, ite_mul]
    constructor
    · intro h i
      funext j
      rw [← col, h]
    · intro h
      funext ⟨i,j⟩
      exact (col i j).trans (congrFun (h i) j)
  have both (A : Sq I) (B : Sq J) (ha : A * A = A) (hb : B * B = B)
      (h : (A ⊗ₖ B) *ᵥ v = v) : L A *ᵥ v = v ∧ D B *ᵥ v = v := by
    constructor
    · calc
        L A *ᵥ v = L A *ᵥ ((A ⊗ₖ B) *ᵥ v) := congrArg (L A *ᵥ ·) h.symm
        _ = v := by
          unfold L
          rw [mulVec_mulVec, ← mul_kronecker_mul, ha, Matrix.one_mul, h]
    · calc
        D B *ᵥ v = D B *ᵥ ((A ⊗ₖ B) *ᵥ v) := congrArg (D B *ᵥ ·) h.symm
        _ = v := by
          unfold D
          rw [mulVec_mulVec, ← mul_kronecker_mul, hb, Matrix.one_mul, h]
  obtain ⟨lp,dp⟩ := both P P' hp hp' hv
  obtain ⟨lq,dq⟩ := both Q Q' hq hq' hw
  have lr := (left R).mpr (fun j => fix _ ((left P).mp lp j) ((left Q).mp lq j))
  have dr := (right R').mpr (fun i => fix' _ ((right P').mp dp i) ((right Q').mp dq i))
  have prod : R ⊗ₖ R' = L R * D R' := by
    unfold L D
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [prod, ← mulVec_mulVec, dr, lr]

theorem CommonProj.tensor (h : CommonProj P Q R) (hp : P * P = P) (hq : Q * Q = Q)
    (n : ℕ) :
    CommonProj (tensorPowerMat P n) (tensorPowerMat Q n) (tensorPowerMat R n) := by
  classical
  induction n with
  | zero =>
    rw [jdGram_zero, jdGram_zero, jdGram_zero]
    exact ⟨Matrix.isHermitian_one, Matrix.one_mul _, Matrix.one_mul _, Matrix.one_mul _,
      fun _ hx _ => hx⟩
  | succ n ih =>
    let e : (Fin (n+1) → I) ≃ (Fin n → I) × I :=
      (Fin.snocEquiv (fun _ : Fin (n+1) => I)).symm.trans (Equiv.prodComm _ _)
    have step := ih.kron h (by rw [tensorPowerMat_mul, hp])
      (by rw [tensorPowerMat_mul, hq]) hp hq
    rw [← jdGram_succ, ← jdGram_succ, ← jdGram_succ]
    exact step.reindex e

end WordFixed
#print axioms WordFixed.CommonProj.reindex
#print axioms WordFixed.CommonProj.kron
#print axioms WordFixed.CommonProj.tensor
