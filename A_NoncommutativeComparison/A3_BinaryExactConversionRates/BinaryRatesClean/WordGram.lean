import SymColumn

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
set_option maxHeartbeats 1300000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] {n : ℕ}

def mixedGram (G : J → Sq D) (a : Fin n → J) : Sq (Fin n → D) :=
  Matrix.of fun x y => ∏ i, G (a i) (x i) (y i)

omit [Fintype D] [DecidableEq D] [DecidableEq J] in
theorem mixed_sum (G : J → Sq D) (n : ℕ) :
    (∑ a : Fin n → J, mixedGram G a) = tensorPowerMat (∑ j, G j) n := by
  ext x y : 1
  simp only [Matrix.sum_apply,mixedGram,Matrix.of_apply,tensorPowerMat_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J) (fun i j => G j (x i) (y i))).symm

omit [Fintype J] in
theorem word_permutation {a b : Fin n → J} (h : wordType a = wordType b) :
    ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ := by
  let e (j : J) : {i // b i = j} ≃ {i // a i = j} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact congrFun h.symm j)
  refine ⟨((Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv a),?_⟩
  funext i
  exact (e (b i) ⟨i,rfl⟩).property.symm

omit [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] in
theorem mixed_perm (G : J → Sq D) (a : Fin n → J) (σ : Equiv.Perm (Fin n))
    (x y : Fin n → D) :
    mixedGram G (a ∘ σ) (x ∘ σ) (y ∘ σ) = mixedGram G a x y :=
  Equiv.prod_comp σ (fun i => G (a i) (x i) (y i))

omit [Fintype J] in
theorem mixed_same (G : J → Sq D) {a b : Fin n → J} (h : wordType a = wordType b) :
    (symColumn D n)ᴴ * mixedGram G a * symColumn D n =
      (symColumn D n)ᴴ * mixedGram G b * symColumn D n := by
  obtain ⟨σ,rfl⟩ := word_permutation h
  let e : (Fin n → D) ≃ (Fin n → D) := Equiv.arrowCongr σ.symm (Equiv.refl D)
  have eq (x : Fin n → D) : e x = x ∘ σ := rfl
  ext i j : 1
  simp only [Matrix.mul_apply,conjTranspose_apply]
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  rw [eq,sym_perm]
  apply congrArg (· * symColumn D n x j)
  refine Fintype.sum_equiv e _ _ (fun y => ?_)
  rw [eq,sym_perm,mixed_perm]

end CongruentForms
#print axioms CongruentForms.mixedGram
#print axioms CongruentForms.mixed_sum
#print axioms CongruentForms.word_permutation
#print axioms CongruentForms.mixed_perm
#print axioms CongruentForms.mixed_same
