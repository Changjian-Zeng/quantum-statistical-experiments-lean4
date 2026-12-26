import LayerConclusion
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms RayForms Polynomial
set_option maxHeartbeats 1400000

theorem arc_polynomial {J : Type} [Fintype J] (p : J → Polynomial ℂ) :
    ∃ k : ℕ, ∀ j, (Fintype.card (Fin (k+1)) : ℂ)⁻¹ *
      (∑ i : Fin (k+1), (p j).eval (phaseAt i)) = (p j).eval 0 := by
  let k := ∑ j, (p j).natDegree
  have power (m : ℕ) (hm : m ≤ k) :
      (Fintype.card (Fin (k+1)) : ℂ)⁻¹ * (∑ i : Fin (k+1), phaseAt i ^ m) = (0 : ℂ)^m := by
    rcases Nat.eq_zero_or_pos m with rfl|hp
    · have nz : (Fintype.card (Fin (k+1)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ nz]
    · rw [phase_zero hp hm, mul_zero, zero_pow hp.ne']
  refine ⟨k, fun j => ?_⟩
  have le : (p j).natDegree ≤ k := Finset.single_le_sum
    (f := fun a => (p a).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simp only [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := (Nat.le_of_lt_succ (Finset.mem_range.mp hm)).trans le
  rw [← Finset.mul_sum, mul_left_comm, power m h]

theorem arc_tensor {D : Type} [Fintype D] [DecidableEq D] (P : Sq D) (n : ℕ)
    (q : Polynomial ℂ) :
    ∃ k : ℕ, (Fintype.card (Fin (k+1)) : ℂ)⁻¹ •
      (∑ i : Fin (k+1), ((q.eval (phaseAt i))^n) •
        tensorPowerMat (P + phaseAt i • (1-P)) n) =
      ((q.eval 0)^n) • tensorPowerMat P n := by
  let p := fun a : (Fin n → D) × (Fin n → D) => q^n *
    ∏ j, (C (P (a.1 j) (a.2 j)) + X * C ((1 - P) (a.1 j) (a.2 j)))
  obtain ⟨k, h⟩ := arc_polynomial p
  refine ⟨k, ?_⟩
  ext a b : 1
  simpa only [p, eval_mul, eval_pow, eval_prod, eval_add, eval_C, eval_X, zero_mul, add_zero,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, tensorPowerMat_apply, Matrix.add_apply]
    using h (a,b)

theorem arc_entries {D : Type} [Fintype D] [DecidableEq D] (P : Sq D) (n : ℕ)
    (q : Polynomial ℂ) :
    ∃ k : ℕ, (Fintype.card (Fin (k+1)) : ℂ)⁻¹ •
      (∑ i : Fin (k+1), ((q.eval (phaseAt i))^n) •
        symAct (P + phaseAt i • (1-P)) n) =
      ((q.eval 0)^n) • symAct P n := by
  obtain ⟨k, h⟩ := arc_tensor P n q
  refine ⟨k, ?_⟩
  have e := congrArg (fun A => (symColumn D n)ᴴ * A * symColumn D n) h
  simpa only [symAct_tensor, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    using e

end NearForms
#print axioms NearForms.arc_polynomial
#print axioms NearForms.arc_tensor
#print axioms NearForms.arc_entries
