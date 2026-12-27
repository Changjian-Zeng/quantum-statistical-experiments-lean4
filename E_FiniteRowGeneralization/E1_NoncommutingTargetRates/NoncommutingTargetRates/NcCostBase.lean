import Mathlib

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

abbrev Space (m : ℕ) (D I : Type) := (Fin m → D) × I
abbrev OpIndex (m : ℕ) (D I : Type) := (Fin m → D × D) × I × I
abbrev Super (m : ℕ) (D I O : Type) := Matrix (OpIndex m D O) (OpIndex m D I) ℂ
abbrev Letter (D : Type) := Unit ⊕ ((D × D) × (D × D))
abbrev Atom (m : ℕ) (D I O : Type) := (Fin m → Letter D) × (O × O) × (I × I)

def opPair (m : ℕ) (D I : Type) : OpIndex m D I ≃ Space m D I × Space m D I where
  toFun x := ((fun i => (x.1 i).1,x.2.1),(fun i => (x.1 i).2,x.2.2))
  invFun x := (fun i => (x.1.1 i,x.2.1 i),x.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

scoped notation "SuperMat" => (fun (m : ℕ) (D I O : Type) [DecidableEq D] [DecidableEq I]
    (f : Matrix (Space m D I) (Space m D I) ℂ →ₗ[ℂ] Matrix (Space m D O) (Space m D O) ℂ) =>
  Matrix.of fun x y => f (Matrix.single (Prod.fst (opPair m D I y)) (Prod.snd (opPair m D I y)) 1)
    (Prod.fst (opPair m D O x)) (Prod.snd (opPair m D O x)))

scoped notation "LetterMat" => (fun {D : Type} [DecidableEq D] (a : Letter D) =>
  Sum.elim (fun _ => (1 : Matrix (D × D) (D × D) ℂ))
    (fun e => Matrix.single (Prod.fst e) (Prod.snd e) 1) a)

scoped notation "LetterWeight" => (fun {D : Type} (M : ℝ) (a : Letter D) =>
  Sum.elim (fun _ => (1:ℝ)) (fun _ => M) a)

scoped notation "SuperTensor" => (fun {m : ℕ} {D I O : Type}
    (F : Fin m → Matrix (D × D) (D × D) ℂ) (R : Matrix (O × O) (I × I) ℂ) =>
  Matrix.of fun (x : OpIndex m D O) (y : OpIndex m D I) =>
    R (Prod.snd x) (Prod.snd y) * ∏ i, F i (Prod.fst x i) (Prod.fst y i))

scoped notation "AtomMat" => (fun {m : ℕ} {D I O : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] (a : Atom m D I O) =>
  SuperTensor (fun i => LetterMat (Prod.fst a i))
    (Matrix.single (Prod.fst (Prod.snd a)) (Prod.snd (Prod.snd a)) 1))

scoped notation "AtomWeight" => (fun {m : ℕ} {D I O : Type} (M : ℝ) (a : Atom m D I O) =>
  ∏ i, LetterWeight M (Prod.fst a i))

omit [DecidableEq D] [DecidableEq I] [DecidableEq O] in
theorem letter_weight_ge {M : ℝ} (h : 1 ≤ M) (a : Letter D) :
    1 ≤ LetterWeight M a := by
  cases a <;> simp [h]

omit [DecidableEq D] [DecidableEq I] [DecidableEq O] in
theorem atom_weight_ge {M : ℝ} (h : 1 ≤ M) (a : Atom m D I O) :
    1 ≤ AtomWeight M a := by
  simpa only [prod_const_one] using prod_le_prod₀ (s := univ)
    (fun _ _ => zero_le_one) (fun i _ => letter_weight_ge h (a.1 i))

end NoncommutingTargetRates
