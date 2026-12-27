import LpiEffBound

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

def effMask (Q : Sq D) (s : Finset (Fin u)) : Sq (Fin u → D) :=
  SlotTensor (fun i => if i ∈ s then Q else 1)

theorem eff_mask_lift (Q : Sq D) (s : Finset (Fin u)) (e : Fin n ≃ s) :
    effMask Q s = effLift s e (Tens n Q) := by
  ext x y
  unfold effMask
  rw [eff_lift_apply]
  simp only [Matrix.of_apply]
  rw [eff_split_prod s e]
  have h (j : Fin n) : slotIndex s e j ∈ s := (e j).property
  simp only [h,ite_true]
  by_cases he : ∀ j ∉ s, x j = y j
  · rw [ite_eq_left he]
    have ho : (∏ j : {i // i ∉ s}, (if j.val ∈ s then Q else (1:Sq D)) (x j) (y j)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      rw [ite_eq_right j.property,Matrix.one_apply,ite_eq_left (he j j.property)]
    rw [ho,mul_one]
    rfl
  rw [ite_eq_right he]
  push Not at he
  obtain ⟨j,hj,hxy⟩ := he
  have hz : (∏ k : {i // i ∉ s}, (if k.val ∈ s then Q else (1:Sq D)) (x k) (y k)) = 0 := by
    apply Finset.prod_eq_zero (mem_univ (⟨j,hj⟩ : {i // i ∉ s}))
    simp [hj,hxy]
  rw [hz,mul_zero]

theorem eff_mask_embed (Q : Sq D) (s : Finset (Fin u)) :
    effMask Q s = slotEmbed s (resetPow Q) := by
  rw [eff_mask_lift Q s (localSort s)]
  unfold effLift
  congr 1
  ext x y
  exact (localSort s).prod_comp (fun j => Q (x j) (y j))

theorem eff_mask_full (Q : Sq D) :
    effMask Q (univ : Finset (Fin u)) = Tens u Q := by
  unfold effMask
  simp

variable [Fintype D]

theorem eff_mask_union (Q : Sq D) (h : Q*Q=Q) (s t : Finset (Fin u)) :
    effMask Q (s ∪ t) = effMask Q s * effMask Q t := by
  unfold effMask
  rw [slot_tensor_mul]
  congr 1
  funext j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs,ht,h]

theorem eff_mask_disjoint (Q : Sq D) (s t : Finset (Fin u)) (h : Disjoint s t)
    (e : Fin n ≃ s) (A : Sq (Fin n → D)) :
    effMask Q t * effLift s e A = effLift s e A * effMask Q t := by
  let R (i : Fin u) := if i ∈ t then Q else 1
  let W : Sq (OtherSlots s D) := Matrix.of fun x y => ∏ i, R i.val (x i) (y i)
  have he : effMask Q t = ((1:Sq (Fin n → D)) ⊗ₖ W).submatrix
      (effSplit s e) (effSplit s e) := by
    ext x y
    change ∏ j, R j (x j) (y j) = _
    rw [eff_split_prod s e,submatrix_apply,kroneckerMap_apply]
    have h' (i : Fin n) : R (slotIndex s e i) = 1 :=
      ite_eq_right (Finset.disjoint_left.mp h (e i).property)
    simp only [h']
    have h1 : Tens n (1:Sq D) = 1 := by
      ext a b
      rw [Matrix.one_apply]
      by_cases hab : a = b
      · subst b; simp
      rw [ite_eq_right hab]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
      exact Finset.prod_eq_zero (mem_univ j) (Matrix.one_apply_ne hj)
    exact congrArg (fun M : Sq (Fin n → D) =>
      M (x ∘ slotIndex s e) (y ∘ slotIndex s e) * W (effSplit s e x).2 (effSplit s e y).2) h1
  rw [he,eff_split_lift,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

end LocalPolynomialInterpolation
