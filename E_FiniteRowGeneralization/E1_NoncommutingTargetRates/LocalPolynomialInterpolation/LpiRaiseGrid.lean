import LpiFill

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
variable {P : Finset T → Sq D} {g : Finset T → ℕ → MvPolynomial (D × D) ℂ}
  {d l b K : ℕ} {A M : ℝ} {t : Finset T}

theorem raise_grid (hp : Grid P) (hb : GridBounds P K A) (hM : 1 ≤ M)
    (ho : DataTo P g d (K*l) (b*l) (M^l)) (hl : 1 ≤ l) :
    ∃ f, DataTo P f (d+1) l ((b+1)*l) ((A^(3*b+5)*M)^l) := by
  classical
  choose! F hF he using fun t : Finset T => fun ht : t.card ≤ d+1 =>
    node_fill hp hb hM ho ht hl
  let f s := if (s : Finset T).card ≤ d then g s else F s
  have ew (s : Finset T) (h : s.card ≤ d) : f s = g s := by simp only [f, h, ite_true]
  have en (s : Finset T) (h : ¬s.card ≤ d) : f s = F s := by simp only [f, h, ite_false]
  refine ⟨f,?_,?_⟩
  · intro s hs
    by_cases e : s.card ≤ d
    · rw [ew s e]
      obtain ⟨h0,hh,hq,hz,hm⟩ := ho.1 s e
      refine ⟨h0,hh,hq,fun n hn => hz n ?_,fun n => (hm n).trans ?_⟩
      · rw [Nat.add_mul,one_mul] at hn
        omega
      apply pow_le_pow_left₀ (zero_le_one.trans hM)
      exact le_mul_of_one_le_left (zero_le_one.trans hM) (one_le_pow₀ hb.2.1)
    rw [en s e]
    exact hF s hs
  intro s t ht hst
  by_cases h : s = t
  · subst s
    exact match_self _ _ _
  have a : s.card < t.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst,h⟩)
  rw [ew s (by omega)]
  by_cases e : t.card ≤ d
  · rw [ew t e]
    intro n
    exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left l hb.1) (ho.2 s t e hst n)
  rw [en t e]
  exact he t ht s (lower_spec.mpr ⟨hst,a⟩)


end LocalPolynomialInterpolation
