import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon BlockDiagMemory

theorem word_action {D : Type} [Fintype D] (A : Sq D) (z : D → ℂ) (m : ℕ) :
    wordVector (A *ᵥ z) m = tensorPowerMat A m *ᵥ wordVector z m := by
  funext u
  simp only [wordVector, mulVec, dotProduct, tensorPowerMat_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i t => A (u i) t * z t)

theorem shifted_word {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (h : A.IsHermitian) (z : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    amplitude (A *ᵥ z) m j = amplitude z m (tensorPowerMat A m *ᵥ j) := by
  rw [amplitude, amplitude, word_action, star_mulVec,
    tensorPowerMat_conjTranspose, h.eq, ← dotProduct_mulVec]

end CircleLimits

#print axioms CircleLimits.word_action
#print axioms CircleLimits.shifted_word
