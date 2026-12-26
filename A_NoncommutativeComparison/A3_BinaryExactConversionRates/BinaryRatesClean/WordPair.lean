import AreaIntegral

noncomputable section
namespace SphereMoments
open CircleLimits MeasureTheory

variable {D : Type} {m : ℕ}

def wordPair (a b : Fin m → D) (z : D → ℂ) : ℂ :=
  wordVector z m a * star (wordVector z m b)

theorem word_pair_scale (a b : Fin m → D) (z : D → ℂ) (r : ℝ) :
    wordPair a b (r • z) = ((r^(2*m) : ℝ) : ℂ) * wordPair a b z := by
  have e (u : Fin m → D) : wordVector (r • z) m u = (r : ℂ)^m * wordVector z m u := by
    simp only [wordVector, Pi.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [wordPair, e, e, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_pow, two_mul, pow_add, wordPair, Complex.star_def]
  ring

theorem word_pair_continuous (a b : Fin m → D) : Continuous (wordPair a b) := by
  unfold wordPair wordVector
  fun_prop

variable [Fintype D]

theorem word_pair_integrable [Nonempty D] (a b : Fin m → D) :
    Integrable (wordPair a b) (directions D) := by
  let _ := shell_finite D
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have c := word_pair_continuous a b
  rw [directions_iff c.stronglyMeasurable, ← integrableOn_univ]
  exact (c.comp shell_continuous).continuousOn.integrableOn_compact isCompact_univ

theorem pair_sum {z : D → ℂ} (u : star z ⬝ᵥ z = 1) (m : ℕ) :
    ∑ a : Fin m → D, wordPair a a z = 1 := by
  have e : ∑ i, z i * star (z i) = 1 := by
    simpa only [dotProduct, Pi.star_apply, mul_comm] using u
  have t := Fintype.sum_pow (fun i => z i * star (z i)) m
  rw [e, one_pow] at t
  simpa only [wordPair, wordVector, RCLike.star_def, map_prod, Finset.prod_mul_distrib]
    using t.symm

end SphereMoments

#print axioms SphereMoments.wordPair
#print axioms SphereMoments.word_pair_scale
#print axioms SphereMoments.word_pair_continuous
#print axioms SphereMoments.word_pair_integrable
#print axioms SphereMoments.pair_sum
