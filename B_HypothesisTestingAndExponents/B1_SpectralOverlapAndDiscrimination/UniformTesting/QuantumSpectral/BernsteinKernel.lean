import QuantumSpectral.PhaseExampleGrid

/-! A finite interpolation kernel for the radial derivative of a polynomial. -/
noncomputable section
namespace QuantumSpectral
open Finset
open scoped ComplexConjugate

def radialKernel (D : ℕ) (x : Circle) : ℂ :=
  conj ((x : ℂ)^D) * ((‖∑ a ∈ range D, (x:ℂ)^a‖^2 : ℝ) : ℂ)

variable {N : ℕ} {p : Fin N → Circle} {w : Fin N → ℝ}

private theorem grid_pair {M : ℕ} (hw : Prior w)
    (mom : ∀ k : ℕ, k ≤ M → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k)
    (a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    (∑ i, w i • ((p i:ℂ)^a * conj ((p i:ℂ)^b))) = if a = b then 1 else 0 := by
  have un (i : Fin N) (j : ℕ) : (p i:ℂ)^j * conj ((p i:ℂ)^j) = 1 := by
    rw [Complex.mul_conj']
    simp [norm_pow]
  have above (r s : ℕ) (lt : s < r) (hr : r ≤ M) :
      (∑ i, w i • ((p i:ℂ)^r * conj ((p i:ℂ)^s))) = 0 := by
    have e (i : Fin N) : (p i:ℂ)^r * conj ((p i:ℂ)^s) = (p i:ℂ)^(r-s) := by
      rw [← pow_sub_mul_pow _ lt.le, mul_assoc, un, mul_one]
    simp_rw [e]
    rw [mom _ (by omega), zero_pow (by omega : r-s ≠ 0)]
  split_ifs with eq
  · subst b
    simp only [un, ← sum_smul, hw.2, one_smul]
  rcases lt_or_gt_of_ne eq with lt | gt
  · have e := congrArg conj (above b a lt hb)
    simpa only [map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal,
      starRingEnd_self_apply, map_zero, mul_comm (conj _)] using e
  · exact above a b gt ha

private theorem kernel_count (D j : ℕ) (hj : j ≤ D) :
    (∑ b ∈ range D, ∑ a ∈ range D, if j+a = D+b then (1 : ℂ) else 0) = j := by
  have eq (b a : ℕ) : j+a = D+b ↔ a = D-j+b := by omega
  have sets : {b ∈ range D | D-j+b ∈ range D} = range j := by
    ext b
    simp only [mem_filter, mem_range]
    omega
  simp only [eq, sum_ite_eq']
  rw [← sum_filter, sets]
  simp

theorem kernel_value {D : ℕ} (hw : Prior w)
    (mom : ∀ k : ℕ, k ≤ 2*D → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k)
    (j : ℕ) (hj : j ≤ D) :
    (∑ i, w i • ((p i:ℂ)^j * radialKernel D (p i))) = j := by
  have expand (x : Circle) : (x:ℂ)^j * radialKernel D x =
      ∑ b ∈ range D, ∑ a ∈ range D, (x:ℂ)^(j+a) * conj ((x:ℂ)^(D+b)) := by
    simp only [radialKernel, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      pow_add, map_mul]
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul, mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp only [expand, Finset.smul_sum]
  rw [sum_comm, ← kernel_count D j hj]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  exact grid_pair hw mom _ _ (by have := mem_range.mp ha; omega)
    (by have := mem_range.mp hb; omega)

theorem kernel_mass {D : ℕ} (hw : Prior w)
    (mom : ∀ k : ℕ, k ≤ 2*D → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k) :
    (∑ i, w i * ‖radialKernel D (p i)‖) = D := by
  have e (x : Circle) : (x:ℂ)^D * radialKernel D x = (‖radialKernel D x‖:ℂ) := by
    have u : (x:ℂ)^D * conj ((x:ℂ)^D) = 1 := by
      rw [Complex.mul_conj']
      simp [norm_pow]
    rw [radialKernel, ← mul_assoc, u, one_mul]
    simp [norm_pow]
  apply Complex.ofReal_injective
  simpa only [e, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast] using kernel_value hw mom D le_rfl

end QuantumSpectral
