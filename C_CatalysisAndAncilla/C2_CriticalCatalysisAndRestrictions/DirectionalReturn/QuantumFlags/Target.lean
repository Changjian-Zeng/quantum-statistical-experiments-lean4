import QuantumFlags.PairStates
import QuantumFlags.StableMargin

/-! The five-dimensional target uses the same rank-one preparation on
both rows. Its measurement in the label basis gives the tested law. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

def labelLaw (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cons (4 / 15) (fun i => (11 / 15) * u i)

def flagVector : Fin 5 → ℂ := Fin.cons 1 (fun i => if i = 0 then 1 else 0)

def target (u : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  ((1 - eta : ℝ) : ℂ) • diagonal (fun i => (labelLaw u i : ℂ)) +
    ((eta / 2 : ℝ) : ℂ) • vecMulVec flagVector (star flagVector)

theorem target_apply (u : Fin 4 → ℝ) (i j : Fin 5) :
    target u i j = ((1 - eta : ℝ) : ℂ) * (if i = j then (labelLaw u i : ℂ) else 0) +
      ((eta / 2 : ℝ) : ℂ) * (flagVector i * star (flagVector j)) := by
  simp only [target, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]

theorem target_diagonal (u : Fin 4 → ℝ) (i : Fin 5) :
    target u i i = (flagged u i : ℂ) := by
  cases i using Fin.cases with
  | zero =>
    norm_num [target_apply, labelLaw, flagVector, flagged, RCLike.star_def]
  | succ j =>
    by_cases h : j = 0 <;>
      norm_num [target_apply, labelLaw, flagVector, flagged, RCLike.star_def, h] <;> ring

theorem target_diagonal_re (u : Fin 4 → ℝ) (i : Fin 5) :
    (target u i i).re = flagged u i := by
  rw [target_diagonal, Complex.ofReal_re]

theorem target_posDef (u : Fin 4 → ℝ) (hu : ∀ i, 0 < u i) : (target u).PosDef := by
  have hm : ∀ i, 0 < labelLaw u i := by
    intro i
    cases i using Fin.cases with
    | zero => norm_num [labelLaw]
    | succ j => exact mul_pos (by norm_num : (0 : ℝ) < 11 / 15) (hu j)
  have hd : (diagonal (fun i => (labelLaw u i : ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun i => by exact_mod_cast hm i)
  have hp : (0 : ℂ) < ((1 - eta : ℝ) : ℂ) := by
    exact_mod_cast (sub_pos.mpr eta_lt_one)
  have hq : (0 : ℂ) ≤ ((eta / 2 : ℝ) : ℂ) := by
    exact_mod_cast (div_nonneg eta_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  exact (hd.smul hp).add_posSemidef ((Matrix.posSemidef_vecMulVec_self_star flagVector).smul hq)

theorem target_trace (u : Fin 4 → ℝ) (hu : ∑ i, u i = 1) : (target u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, target_diagonal, ← Complex.ofReal_sum, flagged_mass u hu,
    Complex.ofReal_one]

theorem target_states :
    (target P).PosDef ∧ (target P).trace = 1 ∧ (target Q).PosDef ∧ (target Q).trace = 1 :=
  ⟨target_posDef P P_pos, target_trace P P_sum, target_posDef Q Q_pos, target_trace Q Q_sum⟩

theorem target_commutator :
    ((target P * target Q - target Q * target P) 0 1).re =
      -eta * (1 - eta) * (1 - 4 / 15) * (P 0 - Q 0) / 2 := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, target_apply, labelLaw, flagVector, P, Q,
    RCLike.star_def, eta]

theorem target_noncommuting : target P * target Q ≠ target Q * target P := by
  intro e
  have h := target_commutator
  rw [e, sub_self] at h
  exact flag_commutator_negative.ne h.symm

end QuantumFlags
