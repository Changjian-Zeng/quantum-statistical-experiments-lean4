import QuantumSpectral.Pieces
import QuantumSpectral.Window

/-! A two-dimensional example separating frequent and eventual accuracy.
At odd indices the two states coincide. At even indices they are orthogonal. -/
noncomputable section
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder

namespace Alternating

abbrev M := Mat (Fin 2)

def first : M := Matrix.diagonal fun i => if i = 0 then 1 else 0

def second (n : ℕ) : M := if n % 2 = 0 then 1 - first else first

def cut (n : ℕ) : M := if n % 2 = 0 then first else 0

def loss (x y : ℝ) (n : ℕ) (T : M) : ℝ :=
  risk ((scale x n : ℂ) • first) ((scale y n : ℂ) • second n) T

def Best (x y : ℝ) (T : ℕ → M) : Prop :=
  ∀ n, Eff (T n) ∧ ∀ S : M, Eff S → loss x y n (T n) ≤ loss x y n S

private theorem first_proj : Proj first := by
  constructor
  · simp [first]
  · rw [first, diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

private theorem rest_proj : Proj (1 - first) := by
  constructor
  · rw [conjTranspose_sub, conjTranspose_one, first_proj.1]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, first_proj.2,
      sub_self, sub_zero]

private theorem psd {P : M} (hp : Proj P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hp.1, hp.2] at h

private theorem first_eff : Eff first := ⟨psd first_proj, psd rest_proj⟩

private theorem first_trace : first.trace = 1 := by
  simp [first, Matrix.trace]

private theorem second_proj (n : ℕ) : Proj (second n) := by
  unfold second
  split
  · exact rest_proj
  · exact first_proj

theorem states (n : ℕ) :
    first.PosSemidef ∧ first.trace = 1 ∧ (second n).PosSemidef ∧ (second n).trace = 1 := by
  refine ⟨first_eff.1, first_trace, psd (second_proj n), ?_⟩
  unfold second
  split
  · rw [trace_sub, first_trace]
    norm_num
  · exact first_trace

private theorem loss_eq (x y : ℝ) (n : ℕ) (T : M) :
    loss x y n T = scale x n * (1 - (first * T).trace.re) +
      scale y n * (second n * T).trace.re := by
  simp [loss, risk, Matrix.mul_sub, trace_smul, first_trace]

private theorem reject (T : M) (ht : Eff T) : 0 ≤ 1 - (first * T).trace.re := by
  have h := trace_pos first_proj ht.2
  rwa [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, first_trace, Complex.one_re] at h

private theorem even_error {n : ℕ} (hn : n % 2 = 0) : second n * first = 0 := by
  rw [second, ite_eq_left hn, Matrix.sub_mul, Matrix.one_mul, first_proj.2, sub_self]

private theorem odd_loss {n : ℕ} (hn : n % 2 ≠ 0) (x y : ℝ) (T : M) :
    loss x y n T = scale y n + (scale x n - scale y n) * (1 - (first * T).trace.re) := by
  rw [loss_eq, second, ite_eq_right hn]
  ring

theorem constant_best {x y : ℝ} (hx : y < x) : Best x y (fun _ => first) := by
  intro n
  refine ⟨first_eff, fun T ht => ?_⟩
  by_cases hn : n % 2 = 0
  · rw [loss_eq, first_proj.2, first_trace, Complex.one_re, sub_self, mul_zero,
      even_error hn, trace_zero, Complex.zero_re, mul_zero, add_zero, loss_eq]
    exact add_nonneg (mul_nonneg (scale_pos _ _).le (reject _ ht))
      (mul_nonneg (scale_pos _ _).le (trace_pos (second_proj _) ht.1))
  · rw [odd_loss hn, odd_loss hn, first_proj.2, first_trace, Complex.one_re, sub_self,
      mul_zero, add_zero]
    have le : scale y n ≤ scale x n :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _))
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr le) (reject _ ht))

theorem frequent_zero (x y : ℝ) :
    ∃ᶠ n in atTop, loss x y n first = 0 := by
  refine frequently_atTop.2 fun N => ⟨2*N, by omega, ?_⟩
  have hn : 2*N % 2 = 0 := by omega
  rw [loss_eq, first_proj.2, first_trace, Complex.one_re, sub_self, mul_zero,
    even_error hn, trace_zero, Complex.zero_re, mul_zero, add_zero]

theorem odd_accepts {x y : ℝ} (hx : y < x) (T : ℕ → M) (best : Best x y T)
    (n : ℕ) (hn : n % 2 ≠ 0) : (second n * T n).trace.re = 1 := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have gt : scale y n < scale x n :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx pos)
  have hb := (best n).2 first first_eff
  rw [odd_loss hn, odd_loss hn, first_proj.2, first_trace, Complex.one_re, sub_self,
    mul_zero, add_zero] at hb
  have err : 1 ≤ (first * T n).trace.re := by
    by_contra! lt
    exact (not_lt_of_ge hb) (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr gt) (sub_pos.mpr lt)))
  rw [second, ite_eq_right hn]
  exact le_antisymm (sub_nonneg.mp (reject _ (best n).1)) err

theorem fails {x y : ℝ} (hx : y < x) (T : ℕ → M) (best : Best x y T)
    (v : ℝ) (hv : 0 < v) :
    ¬ (∀ᶠ n in atTop, scale v n * (second n * T n).trace.re ≤ 1) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let n := 2 * N + 1
  have hn : n % 2 ≠ 0 := by unfold n; omega
  have pos : 0 < (n : ℝ) := by unfold n; positivity
  have bad := hN n (by unfold n; omega)
  rw [odd_accepts hx T best n hn, mul_one] at bad
  exact (not_lt_of_ge bad) (Real.one_lt_exp_iff.mpr (mul_pos pos hv))

theorem cut_effect (n : ℕ) : Eff (cut n) := by
  unfold cut
  split
  · exact first_eff
  · exact ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩

theorem cut_fits (d r : ℝ) :
    Fits true d r (fun n => (first * (1 - cut n)).trace.re)
      (fun n => (second n * cut n).trace.re) := by
  refine ⟨d+1, by linarith, r+1, by linarith, ?_, ?_⟩
  · change ∃ᶠ n in atTop, scale (d+1) n * (first * (1 - cut n)).trace.re ≤ 1
    refine frequently_atTop.2 fun N => ⟨2*N, by omega, ?_⟩
    have hn : 2*N % 2 = 0 := by omega
    simp [cut, hn, Matrix.mul_sub, first_proj.2]
  · refine Eventually.of_forall fun n => ?_
    by_cases hn : n % 2 = 0
    · simp [cut, hn, even_error hn]
    · simp [cut, hn]

end Alternating

open Alternating

/-- The frequent window is feasible, yet every sequence of pointwise
minimizers at the given positive weights fails the eventual condition. -/
theorem alternating_counterexample {x y : ℝ} (hx : y < x) (hy : 0 < y) :
    (∀ n, first.PosSemidef ∧ first.trace = 1 ∧
      (second n).PosSemidef ∧ (second n).trace = 1) ∧
    Best x y (fun _ => first) ∧
    (∃ᶠ n in atTop, loss x y n first = 0) ∧
    (∀ T : ℕ → M, Best x y T →
      ¬ Fits true (x/2) (y/2) (fun n => (first * (1 - T n)).trace.re)
        (fun n => (second n * T n).trace.re)) ∧
    (∀ n, Eff (cut n)) ∧
    (∀ d r : ℝ, Fits true d r (fun n => (first * (1 - cut n)).trace.re)
      (fun n => (second n * cut n).trace.re)) := by
  refine ⟨states, constant_best hx, frequent_zero x y, ?_, cut_effect, cut_fits⟩
  rintro T best ⟨_, _, v, hv, _, h⟩
  exact fails hx T best v ((half_pos hy).trans hv) h

end QuantumSpectral
