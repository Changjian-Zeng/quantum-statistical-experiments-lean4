import PolynomialApprox
import PhaseData

noncomputable section
namespace SphereMoments
open Matrix QuantumCommon CircleLimits

variable {D : Type} [Fintype D]

theorem coefficient_bound [Nonempty D] {B : (D → ℂ) → ℝ}
    (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (W : C(D → ℂ, D → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : FieldSpace D) (v : C(D → ℂ, D → ℂ)),
      (∀ z, star z ⬝ᵥ z = 1 → f z = star (W z) ⬝ᵥ v z) →
      mass B m f ≤ C * energy B m v := by
  have c : Continuous (fun z => (star (W z) ⬝ᵥ W z).re) :=
    Complex.continuous_re.comp (W.continuous.star.dotProduct W.continuous)
  obtain ⟨K, h⟩ := unit_bound fun z _ => c.continuousAt (x := z)
  refine ⟨max 0 K, le_max_left _ _, fun f v e => point_energy b p m ?_⟩
  intro z u
  have s : (star (W z) ⬝ᵥ W z).re ≤ max 0 K :=
    le_max_of_le_right ((le_abs_self _).trans (h z u))
  rw [e z u]
  refine (pow_le_pow_left₀ (norm_nonneg _) (jdGram_cauchy (W z) (v z)) 2).trans ?_
  rw [mul_pow, ← jdGram_size_sq, ← jdGram_size_sq]
  exact mul_le_mul_of_nonneg_right s (by rw [jdGram_size_sq]; exact sq_nonneg _)

theorem coefficient_phase {W v : C(D → ℂ, D → ℂ)} {f : FieldSpace D} {m : ℕ}
    (eq : ∀ z, star z ⬝ᵥ z = 1 → f z = star (W z) ⬝ᵥ v z)
    (a : ∀ z, star z ⬝ᵥ z = 1 → ∀ c : ℂ, ‖c‖ = 1 → W (c • z) = c • W z)
    (d : ∀ z, star z ⬝ᵥ z = 1 → ∀ c : ℂ, ‖c‖ = 1 → v (c • z) = c ^ (m+1) • v z) :
    PhaseOrder m f := by
  intro z u c h
  have p : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      h, one_pow, Complex.ofReal_one]
  have q : star (c • z) ⬝ᵥ c • z = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, u, mul_one, p]
  rw [eq _ q, eq _ u, a z u c h, d z u c h, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_succ', ← mul_assoc,
    ← mul_assoc, p, one_mul]

end SphereMoments

#print axioms SphereMoments.coefficient_bound
#print axioms SphereMoments.coefficient_phase
