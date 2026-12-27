import NobResetLocal

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] {m : ℕ}

abbrev OtherSlots (s : Finset (Fin m)) (D : Type) := {i // i ∉ s} → D

def resetOrd (s : Finset (Fin m)) : (Fin m → D) ≃ (s → D) × OtherSlots s D :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => D)

def resetBoth (s : Finset (Fin m)) :
    ((Fin m → D) × S) ≃ ((s → D) × S) × OtherSlots s D :=
  (((resetOrd s).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)).trans
    (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

def resetPow {A : Type} [Fintype A] (P : Sq D) : Sq (A → D) :=
  Matrix.of fun x y => ∏ j, P (x j) (y j)

omit [Fintype D] [DecidableEq D] in
theorem reset_ord_pow (s : Finset (Fin m)) (P : Sq D) :
    Tens m P =
      (resetPow P ⊗ₖ resetPow P).submatrix (resetOrd s) (resetOrd s) := by
  ext x y
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)
    (fun i => P (x i) (y i))).symm using 1
  all_goals simp [resetOrd,resetPow,kroneckerMap_apply]
  left
  exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)

omit [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] in
theorem reset_both_pow (s : Finset (Fin m)) (P : Sq D) (Q : Sq S) :
    Tens m P ⊗ₖ Q =
      ((resetPow P ⊗ₖ Q) ⊗ₖ resetPow P).submatrix (resetBoth s) (resetBoth s) := by
  rw [reset_ord_pow s]
  ext x y
  simp only [kroneckerMap_apply,submatrix_apply]
  change _ = (resetPow P ((resetOrd s x.1).1) ((resetOrd s y.1).1) * Q x.2 y.2) *
    resetPow P ((resetOrd s x.1).2) ((resetOrd s y.1).2)
  ring

omit [Fintype D] [DecidableEq D] in
theorem reset_other_eq (s : Finset (Fin m)) (x y : Fin m → D) :
    (resetOrd s x).2 = (resetOrd s y).2 ↔ ∀ j ∉ s, x j = y j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j,hj⟩
  intro h
  funext j
  exact h j j.property

omit [Fintype D] [Fintype S] in
theorem reset_slot_formula (s : Finset (Fin m)) (A : Sq (s → D)) :
    ((A ⊗ₖ (1:Sq S)) ⊗ₖ (1:Sq (OtherSlots s D))).submatrix (resetBoth s) (resetBoth s) =
      slotEmbed s A ⊗ₖ (1:Sq S) := by
  ext x y
  change (A _ _ * (1:Sq S) x.2 y.2) *
    (1:Sq (OtherSlots s D)) (resetOrd s x.1).2 (resetOrd s y.1).2 =
      (slotEmbed s A) x.1 y.1 * (1:Sq S) x.2 y.2
  simp only [Matrix.one_apply,reset_other_eq]
  by_cases h : ∀ j ∉ s, x.1 j = y.1 j
  · simp only [slotEmbed,of_apply,ite_eq_left h,mul_one]
    rfl
  simp only [slotEmbed,of_apply,ite_eq_right h,mul_zero,zero_mul]

end NonorthogonalBalancing
