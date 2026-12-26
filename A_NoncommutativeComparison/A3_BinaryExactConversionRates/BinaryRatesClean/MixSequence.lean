import SequenceRepair
import MixFrequency
import MixForm

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid SphereMoments MeasureTheory Filter Topology
open scoped MatrixOrder ComplexOrder

theorem mix_sequence {L : Type} [Fintype L] (W : Packet L) (i j : PhaseLabel L)
    (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) (u : a + b = 1)
    (h : ∀ s : Set (Unit → ℂ), ∀ hs : MeasurableSet s, (directions Unit).real s = a →
      (directions Unit).real sᶜ = b → ∀ x : W.D → ℂ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, low (toggle i j hs n) W x ≤ a * low i W x + b * low j W x + ε)
    (δ : ℝ) (d : 0 < δ) :
    ∃ k : PhaseLabel L, freq k = a • freq i + b • freq j ∧
      Real.exp (-δ) • (readOp k W)⁻¹ ≤ a • (readOp i W)⁻¹ + b • (readOp j W)⁻¹ := by
  let _ := directions_prob Unit
  obtain ⟨s,hs,_,a'⟩ := phase_split MeasurableSet.univ p (by rw [probReal_univ]; linarith)
  have b' : (directions Unit).real sᶜ = b := by
    rw [measureReal_compl hs,probReal_univ,a']
    linarith
  have c := toggle_freq i j hs
  rw [a', b'] at c
  refine repair_sequence W (toggle i j hs) _ ?_ ?_ c _ (mix_form W i j a b p q u) ?_ δ d
  · intro l
    exact add_nonneg (mul_nonneg p (freq_nn i l)) (mul_nonneg q (freq_nn j l))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, freq_total, mul_one, u]
  · intro x ε e
    rw [mix_eval W i j a b x]
    exact h s hs a' b' x ε e

end CircleRead
#print axioms CircleRead.mix_sequence
