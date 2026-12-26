import LaurentLabel
import StepEnergy

noncomputable section
namespace CircleRead
open Matrix SphereMoments SphereCalculus MeasureTheory

variable {D L : Type} [Fintype D] [Fintype L]

theorem length_sum (x : D → ℂ) : lengthSq x = ∑ j, ‖x j‖ ^ 2 := by
  simp only [lengthSq, dotProduct, Pi.star_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem vector_integrable (k : PhaseLabel L) (f : L → (Unit → ℂ) → D → ℂ)
    (c : ∀ i, Continuous (f i)) :
    Integrable (fun w => lengthSq (f (k.pick w) w)) (directions Unit) := by
  simp_rw [length_sum]
  exact integrable_finsetSum _ fun j _ => label_sq_int k (fun i w => f i w j)
    (fun i => (continuous_apply j).comp (c i))

theorem vector_laurent (k : PhaseLabel L) (f : L → (Unit → ℂ) → D → ℂ)
    (c : ∀ i, Continuous (f i)) (ε : ℝ) (e : 0 < ε) :
    ∃ P Q : D → Polynomial ℂ, vecAt P 0 = 0 ∧
      (∫ w, lengthSq (f (k.pick w) w - (vecAt P (w ()) + star (vecAt Q (w ()))))
        ∂directions Unit) < ε := by
  let δ := ε / ((Fintype.card D : ℝ) + 1)
  have p : 0 < δ := div_pos e (by positivity)
  choose P Q h a using fun j : D => label_laurent k (fun i w => f i w j)
    (fun i => (continuous_apply j).comp (c i)) δ p
  refine ⟨P, Q, funext h, ?_⟩
  let g := fun (j : D) (i : L) (w : Unit → ℂ) =>
    f i w j - ((P j).eval (w ()) + star ((Q j).eval (w ())))
  have cg (j : D) (i : L) : Continuous (g j i) :=
    ((continuous_apply j).comp (c i)).sub (((P j).continuous.comp (continuous_apply ())).add
      ((Q j).continuous.comp (continuous_apply ())).star)
  simp_rw [length_sum]
  change (∫ w, ∑ j, ‖g j (k.pick w) w‖ ^ 2 ∂directions Unit) < ε
  rw [integral_finsetSum _ fun j _ => label_sq_int k (g j) (cg j)]
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => (a j).le)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have d : ((Fintype.card D : ℝ) + 1) * δ = ε :=
    mul_div_cancel₀ ε (by positivity : (Fintype.card D : ℝ) + 1 ≠ 0)
  linarith only [d, p]

end CircleRead

#print axioms CircleRead.length_sum
#print axioms CircleRead.vector_integrable
#print axioms CircleRead.vector_laurent
