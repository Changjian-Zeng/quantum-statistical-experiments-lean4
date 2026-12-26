import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! Orthogonality of the positive powers on the unit circle forces each
singleton to have zero mass. -/
noncomputable section
namespace QuantumSpectral
open MeasureTheory
open scoped ComplexConjugate

def VanishingMoments (μ : ProbabilityMeasure Circle) : Prop :=
  ∀ k : ℕ, 0 < k → (∫ x : Circle, (x : ℂ)^k ∂(μ : Measure Circle)) = 0

variable {μ : ProbabilityMeasure Circle}

private theorem orthogonal_ratio (h : VanishingMoments μ) (z : Circle) (i j : ℕ) :
    (∫ x : Circle, ((x:ℂ)/z)^i * conj (((x:ℂ)/z)^j) ∂(μ : Measure Circle)) =
      if i = j then 1 else 0 := by
  have unit (x : Circle) (a : ℕ) :
      ((x:ℂ)/z)^a * conj (((x:ℂ)/z)^a) = 1 := by
    rw [Complex.mul_conj']
    simp [norm_pow]
  have above (a b : ℕ) (lt : b < a) :
      (∫ x : Circle, ((x:ℂ)/z)^a * conj (((x:ℂ)/z)^b) ∂(μ : Measure Circle)) = 0 := by
    have eq (x : Circle) :
        ((x:ℂ)/z)^a * conj (((x:ℂ)/z)^b) = (x:ℂ)^(a-b) / (z:ℂ)^(a-b) := by
      rw [← pow_sub_mul_pow _ lt.le, mul_assoc, unit, mul_one, div_pow]
    simp_rw [eq]
    rw [integral_div, h _ (Nat.sub_pos_of_lt lt), zero_div]
  split_ifs with same
  · subst j
    simp_rw [unit]
    simp
  rcases lt_or_gt_of_ne same with lt | gt
  · have eq (x : Circle) : ((x:ℂ)/z)^i * conj (((x:ℂ)/z)^j) =
        conj (((x:ℂ)/z)^j * conj (((x:ℂ)/z)^i)) := by rw [map_mul,starRingEnd_self_apply,mul_comm]
    simp_rw [eq]
    rw [integral_conj, above _ _ lt, map_zero]
  · exact above _ _ gt

def phaseKernel (z : Circle) (n : ℕ) (x : Circle) : ℂ :=
  ∑ i ∈ Finset.range n, ((x:ℂ)/z)^i

theorem phase_kernel_integral (h : VanishingMoments μ) (z : Circle) (n : ℕ) :
    (∫ x, ‖phaseKernel z n x‖^2 ∂(μ : Measure Circle)) = (n : ℝ) := by
  have coe : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  let m := (μ : Measure Circle)
  have integ (i j : ℕ) : Integrable
      (fun x : Circle => ((x:ℂ)/z)^i * conj (((x:ℂ)/z)^j)) m :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_natCast]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', phaseKernel, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum (Finset.range n) (fun j _ => integrable_finsetSum (Finset.range n)
    fun i _ => integ i j)]
  calc
    _ = ∑ _j ∈ Finset.range n, (1:ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum (Finset.range n) (fun i _ => integ i j)]
      simp only [m, orthogonal_ratio h z, Finset.sum_ite_eq', ite_eq_left hj]
    _ = _ := by simp

theorem moments_diffuse (h : VanishingMoments μ) (z : Circle) :
    (μ : Measure Circle) {z} = 0 := by
  let m := (μ : Measure Circle)
  have coe : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  have bound (n : ℕ) : m.real {z} * (n:ℝ)^2 ≤ n := by
    let f (x : Circle) := ‖phaseKernel z n x‖^2
    have cont : Continuous f := by unfold f phaseKernel; fun_prop
    have int : Integrable f m :=
      cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have val : f z = (n:ℝ)^2 := by
      simp [f, phaseKernel]
    have mono := setIntegral_le_integral (μ := m) (s := ({z} : Set Circle)) int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    rw [integral_singleton, smul_eq_mul, val] at mono
    exact mono.trans_eq (phase_kernel_integral h z n)
  by_contra bad
  have pos : 0 < m.real {z} := ENNReal.toReal_pos bad (measure_ne_top _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/m.real {z})
  have np := (one_div_pos.mpr pos).trans hn
  have gt := (div_lt_iff₀' pos).mp hn
  have le := bound n
  rw [pow_two,← mul_assoc] at le
  exact (not_lt_of_ge le) (lt_mul_of_one_lt_left np gt)

end QuantumSpectral
