import CentralTargetRates

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

abbrev ReesVar (σ ι : Type) := Fin 2 ⊕ₗ (σ ⊕ ι)

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

def reesT (d : Mono) : ℕ := d (toLex (.inl 0))
def reesZ (d : Mono) : ℕ := d (toLex (.inl 1))
def reesX (s : Finset σ) (d : Mono) : ℕ := ∑ i ∈ s, d (toLex (.inr (.inl i)))
def reesU (d : Mono) : ℕ := ∑ i : ι, d (toLex (.inr (.inr i)))
def reesDegree (e : ℕ) (d : Mono) : ℕ := reesX univ d + e * reesU d
def reesLevel (d : Mono) : ℕ := reesT d + reesU d
def reesValid (s : Finset σ) (d : Mono) : Prop := reesZ d + reesX s d = reesX univ d

def reesShape (s : Finset σ) (e n D : ℕ) (p : Poly) : Prop :=
  ∀ a ∈ p.support, reesValid s a ∧ reesDegree e a = n ∧ reesLevel a = D

scoped notation "ReesSub" => (fun {α β : Type} (g : β → MvPolynomial α ℂ)
  (i : ReesVar α β) => Sum.elim (fun _ => 1) (Sum.elim X g) (ofLex i))

theorem rees_add (s : Finset σ) (e : ℕ) (a b : Mono) :
    reesX s (a + b) = reesX s a + reesX s b ∧
    reesDegree e (a+b) = reesDegree e a + reesDegree e b ∧
    reesLevel (a+b) = reesLevel a + reesLevel b := by
  simp only [reesX,reesDegree,reesLevel,reesT,reesU,Finsupp.add_apply,
    sum_add_distrib,mul_add]
  exact ⟨trivial,by ac_rfl,by ac_rfl⟩

omit [Fintype ι] in
theorem rees_valid_shift (s : Finset σ) (a b d : Mono)
    (h : reesValid s (a+d)) (hb : reesValid s b) (hd : reesValid s d) :
    reesValid s (a+b) := by
  simp only [reesValid,reesX,reesZ,Finsupp.add_apply,sum_add_distrib] at *
  omega

omit [Fintype σ] [Fintype ι] in
theorem rees_lex [LinearOrder (σ ⊕ ι)] {a b : Mono} (h : toLex a < toLex b) :
    reesT a < reesT b ∨ reesT a = reesT b ∧ reesZ a ≤ reesZ b := by
  obtain ⟨i,hi,lt⟩ : ∃ i, (∀ j, j < i → a j = b j) ∧ a i < b i := h
  change Fin 2 ⊕ (σ ⊕ ι) at i
  cases i with
  | inl i =>
    fin_cases i
    · exact Or.inl lt
    · exact Or.inr ⟨hi _ (Sum.Lex.inl_lt_inl_iff.mpr (show (0:Fin 2) < 1 by decide)),lt.le⟩
  | inr i => exact Or.inr ⟨hi _ (Sum.Lex.inl_lt_inr 0 i),(hi _ (Sum.Lex.inl_lt_inr 1 i)).le⟩

end LocalPolynomialInterpolation
