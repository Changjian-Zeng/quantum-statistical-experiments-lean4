import DirectParts

/-! Homogenizing finite radial truncations preserves complementary sums. -/
noncomputable section
namespace QuantumSpectral
open Matrix

variable {m : ℕ}

def partSum (u : ℕ → Space m → ℂ) (t : ℝ) (n : ℕ) (Z : Space m) : ℂ :=
  ∑ j ∈ Finset.range (n+1), (t : ℂ)^j * Z.trace^(n-j) * u j Z

private theorem poly_trace_pow (k : ℕ) : Poly (fun Z : Space m => Z.trace^k) := by
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  induction k with
  | zero => simpa only [pow_zero] using Poly.const (m := m) 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul tr

theorem partSum_homogeneous (u : ℕ → Space m → ℂ) (t : ℝ) (n : ℕ)
    (h : ∀ j, Homogeneous j (u j)) : Homogeneous n (partSum u t n) := by
  unfold partSum
  refine homogeneous_sum (Finset.range (n+1))
    (fun j Z => (t : ℂ)^j * Z.trace^(n-j) * u j Z) fun j hj => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine (homogeneous_scale_iff n _).mpr ⟨?_, fun c Z => ?_⟩
  · exact ((Poly.const _).mul (poly_trace_pow _)).mul (h j).poly
  · rw [Matrix.trace_smul, smul_eq_mul, mul_pow, (h j).scale]
    have eq : c^n = c^(n-j) * c^j := by rw [← pow_add, Nat.sub_add_cancel le]
    rw [eq]
    ring

open Polynomial

private def radialPoly (u : ℕ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (N+1), C (u j) * X^j

private theorem radial_eval (u : ℕ → ℂ) (N : ℕ) (c : ℂ) :
    (radialPoly u N).eval c = ∑ j ∈ Finset.range (N+1), c^j * u j := by
  unfold radialPoly
  induction Finset.range (N+1) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, eval_add, ih, Finset.sum_insert hi,
      eval_mul, eval_C, eval_pow, eval_X, mul_comm (u i)]

private theorem radial_coeff (u : ℕ → ℂ) (N : ℕ) (h : ∀ j, N < j → u j = 0) (j : ℕ) :
    (radialPoly u N).coeff j = u j := by
  have aux (s : Finset ℕ) :
      (∑ i ∈ s, C (u i) * X^i).coeff j = ∑ i ∈ s, if j = i then u i else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, coeff_add, ih, Finset.sum_insert hi, coeff_C_mul_X_pow]
  rw [radialPoly, aux]
  by_cases hj : N < j
  · rw [h j hj]
    exact Finset.sum_eq_zero fun i hi => by
      have il := Finset.mem_range.mp hi
      simp [show j ≠ i by omega]
  · simp [Finset.mem_range, Nat.lt_succ_of_le (le_of_not_gt hj)]

theorem partSum_compl (u v : ℕ → Space m → ℂ) (t : ℝ) (n : ℕ) (N M : ℕ)
    (eu : ∀ j, N < j → ∀ Z, u j Z = 0) (ev : ∀ j, M < j → ∀ Z, v j Z = 0)
    (e : ∀ (c : ℂ) Z, (∑ j ∈ Finset.range (N+1), c^j * u j Z) +
      (∑ j ∈ Finset.range (M+1), c^j * v j Z) = 1)
    (Z : Space m) : Z.trace^n - partSum u t n Z = partSum v t n Z := by
  have iden : radialPoly (fun j => u j Z) N + radialPoly (fun j => v j Z) M = 1 := by
    refine Polynomial.funext fun c => ?_
    rw [eval_add, radial_eval, radial_eval, eval_one]
    exact e c Z
  have coeff (j : ℕ) : u j Z + v j Z = if j = 0 then 1 else 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff j) iden
    rw [coeff_add, radial_coeff _ _ (fun i hi => eu i hi Z),
      radial_coeff _ _ (fun i hi => ev i hi Z), coeff_one] at h
    exact h
  apply sub_eq_iff_eq_add'.mpr
  rw [partSum, partSum, ← Finset.sum_add_distrib]
  simp only [← mul_add, coeff]
  simp [mul_ite]

end QuantumSpectral

#print axioms QuantumSpectral.partSum
#print axioms QuantumSpectral.poly_trace_pow
#print axioms QuantumSpectral.partSum_homogeneous
#print axioms QuantumSpectral.radialPoly
#print axioms QuantumSpectral.radial_eval
#print axioms QuantumSpectral.radial_coeff
#print axioms QuantumSpectral.partSum_compl
