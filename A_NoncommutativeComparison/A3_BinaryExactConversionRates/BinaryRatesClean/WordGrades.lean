import PhaseData
import GradeUniform

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
variable [DecidableEq D]

def monomialPair (m n : ℕ) (i : ↥(typeSet D (n+m))) (j : ↥(typeSet D n)) (c : ℂ) :
    FieldSpace D where
  toFun x := c * (pureCoord (n+m) x i * star (pureCoord n x j))
  continuous_toFun := continuous_const.mul (((continuous_apply i).comp
    (continuous_pure (n+m))).mul ((continuous_apply j).comp (continuous_pure n)).star)

def wordGrades (x : D → ℂ) (m : ℕ) : ℕ → Submodule ℝ (FieldSpace D)
  | 0 => Submodule.span ℝ {f | ∃ j, symmetricWord D m j ∧ f = wordEval m j}
  | n+1 => Submodule.span ℝ {f |
      (∃ i j c, f = monomialPair (D := D) m (n+1) i j c) ∨
      (n = 0 ∧ ∃ j, symmetricWord D m j ∧ f = driftEval x m j)}

theorem word_target (x : D → ℂ) (m : ℕ) (j) (h : symmetricWord D m j) :
    driftEval x m j ∈ wordGrades x m 1 := by
  rw [wordGrades]
  exact Submodule.subset_span (show _ ∨ _ from Or.inr ⟨rfl, j, h, rfl⟩)

theorem monomial_mem (x : D → ℂ) (m : ℕ) {n : ℕ} (hn : 0 < n) (i j c) :
    monomialPair m n i j c ∈ wordGrades x m n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [wordGrades]
    exact Submodule.subset_span (show _ ∨ _ from Or.inl ⟨i,j,c,rfl⟩)

end SphereMoments
#print axioms SphereMoments.monomialPair
#print axioms SphereMoments.wordGrades
#print axioms SphereMoments.word_target
#print axioms SphereMoments.monomial_mem
