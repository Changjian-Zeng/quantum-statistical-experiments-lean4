import QuantumCommon.AtAngleEval
import QuantumCommon.AtAngleSource
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α β : Type} [Fintype I] [Fintype α] [Fintype β]
  {M : Sq I} {v : α → ℝ} {E : α → Sq I}

theorem AtSpectrum.eval_support_right (h : AtSpectrum M v E) {S : Sq I}
    (hh : S.IsHermitian) (hs : S * M = M) (x : ℝ) :
    atAngleEval v E x * S = atAngleEval v E x := by
  simpa only [conjTranspose_mul, hh.eq, (h.eval_star x).eq] using
    congrArg Matrix.conjTranspose (h.eval_support hs x)

theorem AtSpectrum.eval_unique (h : AtSpectrum M v E) {u : β → ℝ} {F : β → Sq I}
    (g : AtSpectrum M u F) (x : ℝ) :
    atAngleEval v E x = atAngleEval u F x := by
  rw [← h.eval_support_right g.sumH g.support x, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h.eval_left (g.pos i) (g.eig i) x

theorem atAngle_power_exists (h : M.PosSemidef) :
    ∃ p : ℝ → Sq I, ∃ (α : Type) (_ : Fintype α) (v : α → ℝ) (E : α → Sq I),
      AtSpectrum M v E ∧ ∀ x, p x = atAngleEval v E x := by
  classical
  obtain ⟨α,a,v,E,h⟩ := atAngle_spectrum h
  exact ⟨atAngleEval v E,α,a,v,E,h,fun _ => rfl⟩

/-- Powers are taken only on positive eigenspaces. The exponent is x / 2.
The extension outside the positive cone is zero. -/
def atAnglePower (M : Sq I) (x : ℝ) : Sq I := by
  classical
  exact if h : M.PosSemidef then (atAngle_power_exists h).choose x else 0

theorem atAngle_power_spec (h : M.PosSemidef) :
    ∃ (α : Type) (_ : Fintype α) (v : α → ℝ) (E : α → Sq I),
      AtSpectrum M v E ∧ ∀ x, atAnglePower M x = atAngleEval v E x := by
  classical
  simpa only [atAnglePower, dite_eq_left h] using (atAngle_power_exists h).choose_spec

theorem AtSpectrum.power (h : AtSpectrum M v E) (hm : M.PosSemidef) (x : ℝ) :
    atAnglePower M x = atAngleEval v E x := by
  obtain ⟨_,_,_,_,g,he⟩ := atAngle_power_spec hm
  exact (he x).trans (g.eval_unique h x)

theorem AtSpectrum.power_zero (h : AtSpectrum M v E) (hm : M.PosSemidef) :
    atAnglePower M 0 = ∑ i, E i := (h.power hm 0).trans h.eval_zero

theorem atAngle_power_two (h : M.PosSemidef) : atAnglePower M 2 = M := by
  obtain ⟨_,_,_,_,g,he⟩ := atAngle_power_spec h
  rw [he,atAngleEval]
  simpa only [div_self (show (2:ℝ) ≠ 0 by norm_num),Real.rpow_one] using g.expand

end QuantumCommon
