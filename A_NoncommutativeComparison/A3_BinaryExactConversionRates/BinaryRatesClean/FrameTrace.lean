import WordPair
import FrameEntry

noncomputable section
namespace SphereMoments
open CircleLimits CongruentForms MeasureTheory Matrix

theorem frame_trace {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {m : ℕ} {C T : ℂ} (tc : T ≠ 0)
    (h : ∀ a b : Fin m → D, C * (∫ z, wordPair a b z ∂directions D) =
      T * (symColumn D m * (symColumn D m)ᴴ) a b) (a b : Fin m → D) :
    (sizeAt D m : ℂ) * (∫ z, wordPair a b z ∂directions D) =
      (symColumn D m * (symColumn D m)ᴴ) a b := by
  let _ := directions_prob D
  have mass : (∑ i : Fin m → D, ∫ z, wordPair i i z ∂directions D) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => word_pair_integrable i i)]
    have q : (fun z => ∑ i : Fin m → D, wordPair i i z) =ᵐ[directions D] fun _ => (1 : ℂ) :=
      (directions_unit D).mono fun _ u => pair_sum u m
    rw [integral_congr_ae q, integral_const, probReal_univ, one_smul]
  have tr : (∑ i, (symColumn D m * (symColumn D m)ᴴ) i i) = (sizeAt D m : ℂ) := by
    change (symColumn D m * (symColumn D m)ᴴ).trace = _
    rw [Matrix.trace_mul_comm, sym_iso, Matrix.trace_one, sizeAt, Complex.ofReal_natCast]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h i i
  rw [← Finset.mul_sum, ← Finset.mul_sum, mass, tr, mul_one] at e
  apply mul_left_cancel₀ tc
  rw [← mul_assoc, ← e, h a b]

end SphereMoments

#print axioms SphereMoments.frame_trace
