import PatchChart

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2200000
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {n j : ℕ → ℕ} {x : ℝ} {f : ℝ → ℝ}


theorem factor_add (s h k : ℝ) :
    factor s (h+k) = factor s h + exp (s*h) * factor s k := by
  by_cases e : s = 0
  · simp [factor,e]
  simp only [factor,e,ite_false,mul_add,exp_add]
  ring

theorem factor_neg (s h : ℝ) :
    factor s (-h) = -(exp (-(s*h)) * factor s h) := by
  have e := factor_add s (-h) h
  have z : factor s 0 = 0 := by simp [factor]
  rw [neg_add_cancel,z,mul_neg] at e
  linarith

theorem factor_ne (s : ℝ) {h : ℝ} (hh : 0 < h) :
    factor s h ≠ 0 := by
  by_cases e : s = 0
  · simpa [factor,e] using hh.ne'
  simp only [factor,e,ite_false]
  apply div_ne_zero _ e
  rw [sub_ne_zero,Ne,exp_eq_one_iff]
  exact mul_ne_zero e hh.ne'

theorem factor_mult (s h : ℝ) (m : ℕ) :
    factor s (m*h) = ∑ r ∈ Finset.range m, factor s h * exp ((r:ℝ)*(s*h)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,Finset.range_zero,Finset.sum_empty]
    unfold factor
    split <;> simp
  | succ m e =>
    rw [Nat.cast_succ,add_mul,one_mul,factor_add,e,Finset.sum_range_succ,
      show s * (m*h) = (m:ℝ) * (s*h) by ring,mul_comm (exp _)]

theorem moment_pair (s h : ℝ) (m : ℕ) (a b : ℝ) :
    factor s (m*h)*a + factor s (-(m:ℝ)*h)*b =
      factor s h * (∑ r ∈ Finset.range m, exp ((r:ℝ)*(s*h)) *
        (a - exp (-(m:ℝ)*(s*h))*b)) := by
  rw [neg_mul,factor_neg,factor_mult,show s * (m*h) = (m:ℝ)*(s*h) by ring,
    neg_mul,← Finset.mul_sum,← Finset.sum_mul]
  generalize (∑ i ∈ Finset.range m, exp ((i:ℝ)*(s*h))) = v
  ring

def ZeroMoment (s : ℝ → ℝ) (h : ℝ) (m : J → ℕ) (A : Chart J O) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i,
    (factor (s t) (m i*h) * (A.up i t).trace.re +
      factor (s t) (-(m i:ℝ)*h) * (A.down i t).trace.re)) = 0

omit [DecidableEq O] in
theorem ZeroMoment.sum {s : ℝ → ℝ} {h : ℝ} {m : J → ℕ} {A : Chart J O}
    (p : ZeroMoment s h m A) (hh : 0 < h) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, ∑ r ∈ Finset.range (m i),
      exp ((r:ℝ)*(s t*h)) * ((A.up i t).trace.re -
        exp (-(m i:ℝ)*(s t*h)) * (A.down i t).trace.re)) = 0 := by
  have q := p t ht
  simp only [moment_pair,← Finset.mul_sum] at q
  exact (mul_eq_zero.mp q).resolve_left (factor_ne _ hh)

end FlagSplice
