import LpiRaiseGrid

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
theorem grid_stages (P : Finset T → Sq D) (hp : Grid P) (d : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ l : ℕ, 1 ≤ l →
      ∃ g, DataTo P g d l (b*l) (M^l) := by
  obtain ⟨K,A,hb⟩ := grid_bounds P
  induction d with
  | zero =>
    refine ⟨1,le_rfl,1,le_rfl,fun l _ => ⟨fun _ n => if n = 0 then 1 else 0,?_,?_⟩⟩
    · intro s _
      refine ⟨by simp,?_,?_,?_,?_⟩
      · intro i
        by_cases e : i = 0
        · subst i
          simpa using isHomogeneous_one (D×D) ℂ
        simp only [e, ite_false]
        exact isHomogeneous_zero _ _ _
      · intro i
        by_cases e : i = 0 <;> simp [e]
      · intro i hi
        simp only [show i ≠ 0 by omega, ite_false]
      intro i
      rw [one_pow]
      by_cases e : i = 0
      · simp only [e,ite_true]
        exact (mass_one _).le
      simp [e]
    intro s t ht h
    have e : s = t := by
      have es := card_le_card h
      rw [card_eq_zero.mp (by omega : s.card = 0),card_eq_zero.mp (by omega : t.card = 0)]
    subst s
    exact match_self _ _ _
  | succ d ih =>
    obtain ⟨b,hb',M,hM,ho⟩ := ih
    let c := b*K
    refine ⟨c+1,by omega,A^(3*c+5)*M^K,one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hb.2.1) (one_le_pow₀ hM),?_⟩
    intro l hl
    obtain ⟨g,hg⟩ := ho (K*l) (Nat.mul_pos hb.1 hl)
    rw [← Nat.mul_assoc,pow_mul] at hg
    exact raise_grid hp hb (one_le_pow₀ hM) hg hl


end LocalPolynomialInterpolation
