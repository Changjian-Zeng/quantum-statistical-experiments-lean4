import FoldedDecisions

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H K : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]

variable {d n : ℕ} (C : WordFold d n) {X : I → Mat (Fin d)}
  (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

def lossCoefficient (r : ℝ) := 17*r/(1-r)

def foldTail (m d n : ℕ) (t : ℝ) :=
  ((m : ℝ)-1) * ((m : ℝ) * ((n : ℝ)+1)^(d^2) * t)

theorem eliminate_sum {r T S : ℝ} (hr : 0 ≤ r) (hs : r < 1/4) (h : (1-r)*T ≤ S) :
    17*r*T ≤ lossCoefficient r * S := by
  have h1 : 0 < 1-r := by linarith
  rw [lossCoefficient,div_mul_eq_mul_div,le_div_iff₀ h1]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ 17*r by positivity) using 1
  ring

def foldedDeviation (t : ℝ) := deviation (retainedGram (folded_states C hx) w t)

theorem folded_mass_lower (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : 0 < t)
    (he : foldedDeviation C hx w t < 1/4) :
    (1-foldedDeviation C hx w t) *
      gramSum (retainedGram (folded_states C hx) w t)
        (sourceMass (rowLevels (folded_states C hx) w) t) ≤ pairSum (copies X n) w := by
  rw [(folded_decisions C X).2.2.2.2 w]
  exact (pair_mass_bounds (spectral_retains (folded_states C hx) w hw ht) he).1

theorem folded_relative (hw : ∀ i, 0 ≤ w i) (hc : 2 ≤ Fintype.card I)
    {t : ℝ} (ht : 0 < t) (he : foldedDeviation C hx w t < 1/4) :
    |optimum (weighted w) (error (copies X n)) - pairSum (copies X n) w| ≤
      lossCoefficient (foldedDeviation C hx w t) * pairSum (copies X n) w +
        foldTail (Fintype.card I) d n t := by
  refine (folded_additivity C hx w hw hc ht he).trans ?_
  exact add_le_add (eliminate_sum (Real.sqrt_nonneg _) he (folded_mass_lower C hx w hw ht he))
    le_rfl

end MultipleDecisions
