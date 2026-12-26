import QuantumSpectral.ShearMass
import QuantumSpectral.PhaseExampleGrid

/-! A finite product of two Dirichlet kernels with a flat multiplier
on the first band of nonnegative frequencies. -/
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

def crossKernel (D d : ℕ) (x : Circle) : ℂ :=
  conj (phaseKernel 1 D x) * phaseKernel 1 d x

theorem kernel_multiplier (hw : Prior w)
    (mom : ∀ a : ℕ, a ≤ n → ∑ i, w i • ((p i : ℂ)^a) = (0:ℂ)^a)
    (D d j : ℕ) (hD : D ≤ n+1) (hd : d+j ≤ n+1) :
    ∑ i, (w i : ℂ) * crossKernel D d (p i) * (p i : ℂ)^j =
      ∑ b ∈ range d, if b+j < D then (1 : ℂ) else 0 := by
  let T (b a : ℕ) (i : Fin k) :=
    (w i : ℂ) * ((p i : ℂ)^(b+j) * conj ((p i : ℂ)^a))
  have point (i) : (w i : ℂ) * crossKernel D d (p i) * (p i : ℂ)^j =
      ∑ b ∈ range d, ∑ a ∈ range D, T b a i := by
    rw [crossKernel, mul_comm (conj _)]
    simp only [phaseKernel, Circle.coe_one, div_one, map_sum]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    unfold T
    rw [pow_add]
    ring
  simp_rw [point]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have inner (a) (ha : a ∈ range D) :
      ∑ i, T b a i = if b+j = a then (1:ℂ) else 0 := by
    have bb := mem_range.mp hb
    have aa := mem_range.mp ha
    simpa only [Circle.coe_one, div_one] using
      finite_orthogonal p w hw mom 1 (b+j) a (by omega) (by omega)
  rw [sum_comm, sum_congr rfl inner, Finset.sum_ite_eq]
  simp only [mem_range]

theorem kernel_bound (hw : Prior w)
    (mom : ∀ a : ℕ, a ≤ n → ∑ i, w i • ((p i : ℂ)^a) = (0:ℂ)^a)
    (d : ℕ) (hd : 0 < d) (le : 2*d ≤ n+1) :
    ∑ i, ‖(w i : ℂ) * crossKernel (2*d) d (p i) / (d:ℂ)‖ ≤ (3/2:ℝ) := by
  have avg (a : ℕ) (ha : 0 < a) (he : a ≤ n+1) :
      ∑ i, w i * ‖phaseKernel 1 a (p i)‖^2 = (a:ℝ) := by
    obtain _|a := a
    · omega
    exact finite_phase_kernel p w hw (n := a) (fun i hi => mom i (by omega)) 1
  have bound (i : Fin k) :
      w i * ‖crossKernel (2*d) d (p i)‖ ≤
        (w i * ‖phaseKernel 1 (2*d) (p i)‖^2 + w i * ‖phaseKernel 1 d (p i)‖^2)/2 := by
    rw [crossKernel, norm_mul, RCLike.norm_conj, ← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw.1 i)
    linarith only [sq_nonneg (‖phaseKernel 1 (2*d) (p i)‖ - ‖phaseKernel 1 d (p i)‖)]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw.1 _),
    Complex.norm_natCast, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < d)]
  apply (sum_le_sum (s := univ) fun i _ => bound i).trans
  rw [← Finset.sum_div, Finset.sum_add_distrib, avg _ (by omega) le, avg _ hd (by omega)]
  push_cast
  linarith

theorem vallee_weights (N d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, ∃ p : Fin k → Circle, ∃ u : Fin k → ℂ, (∑ i, ‖u i‖) ≤ (3/2:ℝ) ∧
      (∀ j : ℕ, j < d → ∑ i, u i * (p i : ℂ)^j = 1) ∧
      ∀ j : ℕ, 2*d < j → j ≤ N → ∑ i, u i * (p i : ℂ)^j = 0 := by
  obtain ⟨p,w,hw,mom⟩ := phase_grid (N+2*d)
  let u (i : Fin (N+2*d+1)) := (w i : ℂ) * crossKernel (2*d) d (p i) / (d:ℂ)
  refine ⟨_,p,u,kernel_bound p w hw mom d hd (by omega),?_,?_⟩
  · intro j hj
    simp only [u, div_mul_eq_mul_div, ← Finset.sum_div,
      kernel_multiplier p w hw mom (2*d) d j (by omega) (by omega)]
    have eq : (∑ b ∈ range d, if b+j < 2*d then (1 : ℂ) else 0) = ∑ _ ∈ range d, (1:ℂ) :=
      sum_congr rfl fun b hb => ite_eq_left (by have := mem_range.mp hb; omega)
    rw [eq, sum_const, card_range, nsmul_eq_mul, mul_one, div_self]
    exact Nat.cast_ne_zero.mpr hd.ne'
  · intro j hj hN
    simp only [u, div_mul_eq_mul_div, ← Finset.sum_div,
      kernel_multiplier p w hw mom (2*d) d j (by omega) (by omega)]
    rw [sum_eq_zero (fun b _ => ite_eq_right (by omega)), zero_div]

end QuantumSpectral
