import LpiEffBase

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

def slotIndex (s : Finset (Fin u)) (e : Fin n ≃ s) : Fin n ↪ Fin u :=
  e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))

def effLift (s : Finset (Fin u)) (e : Fin n ≃ s) (A : Sq (Fin n → D)) :
    Sq (Fin u → D) :=
  slotEmbed s (A.submatrix (fun x => x ∘ e) (fun x => x ∘ e))

theorem eff_lift_apply (s : Finset (Fin u)) (e : Fin n ≃ s) (A : Sq (Fin n → D))
    (x y : Fin u → D) :
    effLift s e A x y = if ∀ j ∉ s, x j = y j then
        A (x ∘ slotIndex s e) (y ∘ slotIndex s e) else 0 := rfl

theorem eff_lift_one (s : Finset (Fin u)) (e : Fin n ≃ s) :
    effLift s e (1:Sq (Fin n → D)) = 1 := by
  unfold effLift
  exact (congrArg (slotEmbed s) (Matrix.submatrix_one_equiv
    (α := ℂ) (e.symm.arrowCongr (Equiv.refl D)))).trans (slotEmbed_one _)

theorem eff_lift_zero (s : Finset (Fin u)) (e : Fin n ≃ s) :
    effLift s e (0:Sq (Fin n → D)) = 0 := by
  ext x y
  simp [eff_lift_apply]

theorem eff_lift_mul [Fintype D] (s : Finset (Fin u)) (e : Fin n ≃ s) (A B : Sq (Fin n → D)) :
    effLift s e (A * B) = effLift s e A * effLift s e B := by
  unfold effLift
  rw [← slotEmbed_mul]
  congr 1
  exact (Matrix.submatrix_mul_equiv A B _ (e.symm.arrowCongr (Equiv.refl D)) _).symm

theorem eff_lift_star (s : Finset (Fin u)) (e : Fin n ≃ s) (A : Sq (Fin n → D)) :
    effLift s e Aᴴ = (effLift s e A)ᴴ := by
  unfold effLift
  rw [← slotEmbed_star,Matrix.conjTranspose_submatrix]

theorem eff_lift_sum {J : Type} [Fintype J] (s : Finset (Fin u)) (e : Fin n ≃ s)
    (A : J → Sq (Fin n → D)) :
    effLift s e (∑ j, A j) = ∑ j, effLift s e (A j) := by
  ext x y
  by_cases h : ∀ j ∉ s, x j = y j <;> simp [eff_lift_apply,Matrix.sum_apply,h]

theorem eff_lift_symm (s : Finset (Fin u)) (e : Fin n ≃ s)
    {B : ∀ n : ℕ, Sq (Fin n → D)} (hs : ∀ j, SlotSymm (B j)) :
    effLift s e (B n) = localTerm B s := by
  have h : n = s.card := by simpa using Fintype.card_congr e
  subst n
  change _ = effLift s (localSort s) (B _)
  ext x y
  rw [eff_lift_apply,eff_lift_apply]
  split
  · let p := e.trans (localSort s).symm
    have he (z : Fin u → D) : (z ∘ slotIndex s (localSort s)) ∘ p = z ∘ slotIndex s e := by
      funext j
      simp [p,slotIndex]
    simpa only [he] using hs s.card (x ∘ slotIndex s (localSort s))
      (y ∘ slotIndex s (localSort s)) p
  rfl

end LocalPolynomialInterpolation
