import QuantumCommon.GapProfile
import QuantumCommon.GapWord
import QuantumCommon.GapSourcePair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
    [DecidableEq E] [DecidableEq F] [DecidableEq G]
    {P Q : Matrix F F ℂ} {R S : Matrix E E ℂ} {A B : Matrix G G ℂ}
    {v : F → F → ℂ} {w z : F → ℝ} {s : ℝ} {n m : ℕ}

def pureLabels (P Q : Matrix F F ℂ) (v : F → F → ℂ) (w z : F → ℝ) : Prop :=
  (∀ i, ∑ t, ‖v i t‖ ^ 2 = 1) ∧ (∀ i, 0 < w i) ∧
  P = ∑ i, (w i : ℂ) • vecProj (v i) ∧
  Q = ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (v i) ∧
  (∀ s ∈ Set.Icc (0:ℝ) 1, ∑ i, w i * exp (s * z i) = commonProfile P Q s) ∧
  (P * Q ≠ Q * P → ∃ i j, z i ≠ z j ∧ star (v i) ⬝ᵥ v j ≠ 0)

def tiltedLaw (w z : F → ℝ) (s U : ℝ) (i : F) : ℝ := w i * exp (s * z i) / U

theorem pure_labels_exist (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ v w z, pureLabels P Q v w z := by
  obtain ⟨v,w,z,hv,hw,h0,h1,hc⟩ := gap_source hp hq
  exact ⟨v,w,z,hv,hw,h0,h1,hc,fun h => gap_distinct_overlap h h0 h1⟩

theorem tilted_law [Nonempty F] (hp : P.PosDef) (hq : Q.PosDef)
    (h : pureLabels P Q v w z) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (∀ i, 0 < tiltedLaw w z s (commonProfile P Q s) i) ∧
    ∑ i, tiltedLaw w z s (commonProfile P Q s) i = 1 := by
  have hu := gap_profile_pos hp hq hs
  refine ⟨fun i => div_pos (mul_pos (h.2.1 i) (exp_pos _)) hu,?_⟩
  unfold tiltedLaw
  rw [← Finset.sum_div,h.2.2.2.2.1 s hs,div_self hu.ne']

omit [Fintype F] [DecidableEq F] in
theorem tilted_word (w z : F → ℝ) (s U : ℝ) (x : Fin n → F) :
    gapWordWeight (tiltedLaw w z s U) x =
      gapWordWeight w x * exp (s * gapWordSlope z x) / U ^ n := by
  unfold gapWordWeight gapWordSlope tiltedLaw
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.mul_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end QuantumCommon
