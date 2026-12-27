import LpiEffLift

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

def effSplit (s : Finset (Fin u)) (e : Fin n ≃ s) :
    (Fin u → D) ≃ (Fin n → D) × OtherSlots s D :=
  (resetOrd s).trans (Equiv.prodCongr (e.symm.arrowCongr (Equiv.refl D)) (Equiv.refl _))

theorem eff_split_prod {M : Type} [CommMonoid M] (s : Finset (Fin u)) (e : Fin n ≃ s)
    (f : Fin u → M) :
    (∏ i, f i) = (∏ i, f (slotIndex s e i)) * ∏ i : {i // i ∉ s}, f i.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
  congr 1
  convert (e.prod_comp (fun i => f i.val)).symm using 2
  · ext; simp
  rfl

theorem eff_split_lift (s : Finset (Fin u)) (e : Fin n ≃ s)
    (A : Sq (Fin n → D)) :
    effLift s e A = (A ⊗ₖ (1:Sq (OtherSlots s D))).submatrix (effSplit s e) (effSplit s e) := by
  ext x y
  rw [eff_lift_apply]
  change _ = A (x ∘ slotIndex s e) (y ∘ slotIndex s e) *
    (1:Sq (OtherSlots s D)) (resetOrd s x).2 (resetOrd s y).2
  simp only [Matrix.one_apply,reset_other_eq,mul_ite,mul_one,mul_zero]

theorem eff_split_map (s : Finset (Fin u)) (e : Fin n ≃ s) :
    Finset.map (slotIndex s e) univ = s := by
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (e j).property
  intro hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  exact ⟨j,mem_univ j,congrArg Subtype.val hj⟩

end LocalPolynomialInterpolation
