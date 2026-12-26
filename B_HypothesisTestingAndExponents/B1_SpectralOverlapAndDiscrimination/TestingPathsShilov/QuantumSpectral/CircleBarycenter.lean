import QuantumSpectral.SineCoefficients

/-! Finite rotation averages for the inradius of a regular polygon. -/
noncomputable section
namespace QuantumSpectral
open scoped ComplexConjugate
open Finset

variable {k n : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ)

private theorem finite_orthogonal (hw : Prior w)
    (mom : ∀ a : ℕ, a ≤ n → ∑ i, w i • ((p i : ℂ)^a) = (0:ℂ)^a)
    (z : Circle) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    ∑ i, (w i : ℂ) * (((p i:ℂ)/z)^a * conj (((p i:ℂ)/z)^b)) =
      if a = b then 1 else 0 := by
  have unit (x : Circle) (j : ℕ) : ((x:ℂ)/z)^j * conj (((x:ℂ)/z)^j) = 1 := by
    rw [Complex.mul_conj']
    simp
  have above (j l : ℕ) (lt : l < j) (le : j ≤ n) :
      ∑ i, (w i : ℂ) * (((p i:ℂ)/z)^j * conj (((p i:ℂ)/z)^l)) = 0 := by
    have eq (x : Circle) : ((x:ℂ)/z)^j * conj (((x:ℂ)/z)^l) =
        (x:ℂ)^(j-l) / (z:ℂ)^(j-l) := by
      rw [← pow_sub_mul_pow _ lt.le, mul_assoc, unit, mul_one, div_pow]
    have m := mom (j-l) (by omega)
    simp only [Complex.real_smul, zero_pow (Nat.sub_pos_of_lt lt).ne'] at m
    simp only [eq, ← mul_div_assoc, ← Finset.sum_div, m, zero_div]
  split_ifs with same
  · subst b
    simp only [unit, mul_one, ← Complex.ofReal_sum, hw.2, Complex.ofReal_one]
  rcases lt_or_gt_of_ne same with lt|gt
  · have h := congrArg (fun x : ℂ => conj x) (above b a lt hb)
    simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, map_zero] at h
    simpa only [mul_comm (conj _) _] using h
  · exact above a b gt ha

private def kernelWeight (n : ℕ) (c : ℕ → ℝ) (z : Circle) (i : Fin k) : ℝ :=
  w i * ‖∑ a ∈ range n, (c a : ℂ) * ((p i : ℂ)/z)^a‖^2

private theorem shifted (hw : Prior w)
    (mom : ∀ a : ℕ, a ≤ n → ∑ i, w i • ((p i : ℂ)^a) = (0:ℂ)^a)
    (c : ℕ → ℝ) (hc : c n = 0) (z : Circle) (j : ℕ) (hj : j ≤ 1) :
    (∑ i, (kernelWeight p w n c z i : ℂ) * ((p i : ℂ)/z)^j) =
      ∑ a ∈ range n, ((c a * c (a+j) : ℝ) : ℂ) := by
  let T (a b : ℕ) (i : Fin k) := (c a : ℂ) * (c b : ℂ) *
    ((w i : ℂ) * (((p i : ℂ)/z)^(a+j) * conj (((p i : ℂ)/z)^b)))
  have point (i) : (kernelWeight p w n c z i : ℂ) * ((p i : ℂ)/z)^j =
      ∑ a ∈ range n, ∑ b ∈ range n, T a b i := by
    rw [kernelWeight, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
      map_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold T
    rw [map_mul, Complex.conj_ofReal, pow_add]
    ring
  simp_rw [point]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have al : a + j ≤ n := by have := mem_range.mp ha; omega
  have inner (b) (hb : b ∈ range n) : ∑ i, T a b i =
      (c a : ℂ) * (c b : ℂ) * (if a+j = b then 1 else 0) := by
    unfold T
    rw [← Finset.mul_sum, finite_orthogonal p w hw mom z (a+j) b al (mem_range.mp hb).le]
  rw [sum_comm, Finset.sum_congr rfl inner, Complex.ofReal_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rcases al.eq_or_lt with eq|lt
  · simp [eq, hc]
  · simp [mem_range.mpr lt]

theorem circle_barycenter (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : Fin k → Circle, ∀ z : Circle, ∃ w : Fin k → ℝ, Prior w ∧
      ∑ i, w i • (p i : ℂ) = Real.cos (Real.pi / k) • (z:ℂ) := by
  obtain _ | n := k
  · omega
  obtain ⟨p,w,hw,mom⟩ := phase_grid n
  obtain ⟨c,hc,pos,id⟩ := sine_coefficients n (by omega)
  refine ⟨p,fun z => ?_⟩
  let a := kernelWeight p w n c z
  let S := ∑ j ∈ range n, (c j)^2
  have total : ∑ i, a i = S := by
    apply Complex.ofReal_injective
    have h := shifted p w hw mom c hc z 0 (by decide)
    simpa only [pow_zero,mul_one,Nat.add_zero,pow_two,Complex.ofReal_sum,a,S] using h
  have mean : (∑ i, (a i : ℂ) * ((p i : ℂ)/z)) =
      ((Real.cos (Real.pi / (↑(n+1):ℝ)) * S : ℝ) : ℂ) := by
    have h := shifted p w hw mom c hc z 1 le_rfl
    rw [← Complex.ofReal_sum, id] at h
    simpa only [pow_one] using h
  have sp : 0 < S := pos
  refine ⟨fun i => a i / S, ⟨fun i => div_nonneg (mul_nonneg (hw.1 i) (sq_nonneg _)) sp.le,?_⟩,?_⟩
  · rw [← Finset.sum_div,total,div_self sp.ne']
  rw [Complex.real_smul]
  have ne : (z:ℂ) ≠ 0 := by simp
  apply (div_eq_iff ne).mp
  simp only [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div]
  have e : (∑ i, (a i : ℂ) * (p i : ℂ)) / z =
      ((Real.cos (Real.pi / (↑(n+1):ℝ)) * S : ℝ) : ℂ) := by
    simp only [Finset.sum_div, mul_div_assoc]
    exact mean
  rw [div_right_comm, e, Complex.ofReal_mul, mul_div_cancel_right₀ _ (by exact_mod_cast sp.ne')]

end QuantumSpectral
