import QuantumCommon.AltSlack

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {f : Sq I → ℝ} {d ε : ℝ}

omit [Fintype I] in
/-- Removing a strict margin makes the slack positive definite. -/
theorem altSlack_posDef (hd : 0 < d) (hε : 0 < ε)
    (hp : (altSlack f d ε).PosSemidef) : (altSlack f d 0).PosDef := by
  have he : altSlack f d 0 = (ε / d) • (1 : Sq I) + altSlack f d ε := by
    simp only [altSlack, add_zero, add_div, add_smul]
    abel
  rw [he]
  exact (PosDef.one.smul (div_pos hε hd)).add_posSemidef hp

/-- A positive definite slack pairs strictly positively with every
    matrix in a slice of strictly positive trace. -/
theorem altSlack_strict
    (hf : ∀ x y (a b : ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    (hd : 0 < d) (hp : (altSlack f d 0).PosDef) :
    ∀ C ∈ altSlice I d, f C < 0 := by
  intro C hC
  have htr := altSlack_trace f hf hd 0 hC
  have hpos := positive_trace_product hp.posSemidef hC.1
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hpos.1
  by_contra! hn
  have he : (altSlack f d 0 * C).trace.re = 0 := by linarith only [hre, htr, hn]
  have hz := hpos.2.mp (Complex.ext he him.symm)
  have h0 : C = 0 := hp.isUnit.mul_left_cancel (hz.trans (Matrix.mul_zero _).symm)
  have ht := hC.2
  rw [h0, trace_zero] at ht
  exact hd.ne (by exact_mod_cast ht)

end QuantumCommon

