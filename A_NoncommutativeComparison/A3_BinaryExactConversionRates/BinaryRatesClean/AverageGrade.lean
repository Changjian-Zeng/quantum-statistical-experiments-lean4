import AverageKernel
import WordGrades

noncomputable section

namespace SphereMoments

open Matrix MeasureTheory CongruentForms CircleLimits RayForms

theorem average_grade {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (x : D → ℂ) (m : ℕ) {n : ℕ} (hn : 0 < n) (f : FieldSpace D) :
    ∃ g ∈ wordGrades x m n, ∀ z, g z = avgWord m n f z := by
  let F (i : ↥(typeSet D (n + m))) (j : ↥(typeSet D n)) (z : D → ℂ) :=
    star (pureCoord (n + m) z i) * pureCoord n z j * f z
  let c (i : ↥(typeSet D (n + m))) (j : ↥(typeSet D n)) :=
    (sizeAt D n : ℂ) * ∫ z, F i j z ∂directions D
  have fi (i j) : Integrable (F i j) (directions D) := by
    have a : Continuous (F i j) :=
      ((((continuous_apply i).comp (continuous_pure (n + m))).star).mul
        ((continuous_apply j).comp (continuous_pure n))).mul f.continuous
    exact shell_int fun _ _ => a.continuousAt
  refine ⟨∑ i, ∑ j, monomialPair m n i j (c i j), ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      monomial_mem x m hn i j (c i j)
  intro z
  let K (i : ↥(typeSet D (n + m))) (j : ↥(typeSet D n)) :=
    pureCoord (n + m) z i * star (pureCoord n z j)
  have row (i) : Integrable (fun w => ∑ j, F i j w * K i j) (directions D) :=
    integrable_finsetSum _ fun j _ => (fi i j).mul_const (K i j)
  have eq : (fun w => ((axisCoord z w ^ n : ℝ) : ℂ) * ((star w ⬝ᵥ z) ^ m * f w)) =
      fun w => ∑ i, ∑ j, F i j w * K i j := funext (average_kernel m n f z)
  rw [avgWord, eq, integral_finsetSum _ (fun i _ => row i), Finset.mul_sum]
  simp only [ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (fi i j).mul_const (K i j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, ← mul_assoc]
  rfl

end SphereMoments

#print axioms SphereMoments.average_grade
