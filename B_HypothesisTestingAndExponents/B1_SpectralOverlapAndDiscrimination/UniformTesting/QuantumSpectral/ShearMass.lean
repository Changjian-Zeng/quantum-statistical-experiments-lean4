import QuantumSpectral.ShearLower
import QuantumSpectral.CircleMoments

/-! A sharp bound on the aggregate mass at any prescribed circle point.
Saturation characterizes the full equally weighted grid, allowing repeated labels. -/
noncomputable section
namespace QuantumSpectral
open scoped ComplexConjugate

variable {k n : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ)

/-- Aggregate over all occurrences of the same phase. -/
def phaseMass (z : Circle) : ℝ := by
  classical
  exact ∑ i, if p i = z then w i else 0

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

theorem finite_phase_kernel (hw : Prior w)
    (mom : ∀ a : ℕ, a ≤ n → ∑ i, w i • ((p i : ℂ)^a) = (0:ℂ)^a) (z : Circle) :
    ∑ i, w i * ‖phaseKernel z (n+1) (p i)‖^2 = ((n+1 : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', phaseKernel,
    map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _a ∈ Finset.range (n+1), (1:ℂ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_comm]
      have h (b) (hb : b ∈ Finset.range (n+1)) :=
        finite_orthogonal p w hw mom z b a
          (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
      rw [Finset.sum_congr rfl h]
      simp [ha]
    _ = _ := by simp

theorem shear_mass (hw : Prior w) (dom : MixedDom (shearFamily ∘ p) (1 : Space 2) n w)
    (z : Circle) :
    phaseMass p w z ≤ ((↑(n+1) : ℝ))⁻¹ ∧
      (phaseMass p w z = ((↑(n+1) : ℝ))⁻¹ ↔
        ∀ i, 0 < w i → ((p i : ℂ)/(z:ℂ))^(n+1) = 1) := by
  classical
  let N := ((n+1 : ℕ) : ℝ)
  have hp : 0 < N := by unfold N; positivity
  let r (i : Fin k) := w i * ‖phaseKernel z (n+1) (p i)‖^2 -
    (if p i = z then w i else 0) * N^2
  have same (i : Fin k) (h : p i = z) : r i = 0 := by
    have val (l : ℕ) : ‖phaseKernel z l z‖ = (l:ℝ) := by simp [phaseKernel]
    simp [r, h, val, N]
  have diff (i : Fin k) (h : p i ≠ z) :
      r i = w i * ‖phaseKernel z (n+1) (p i)‖^2 := by simp [r, h]
  have pos (i : Fin k) (_ : i ∈ Finset.univ) : 0 ≤ r i := by
    by_cases h : p i = z
    · exact (same i h).ge
    · rw [diff i h]
      exact mul_nonneg (hw.1 i) (sq_nonneg _)
  have total : ∑ i, r i = N - phaseMass p w z * N^2 := by
    unfold r phaseMass
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      finite_phase_kernel p w hw (shear_moments p w hw dom)]
  have eq : ∑ i, r i = (N⁻¹ - phaseMass p w z) * N^2 := by
    rw [total, sub_mul, pow_two, ← mul_assoc N⁻¹, inv_mul_cancel₀ hp.ne', one_mul]
  have lo := Finset.sum_nonneg pos
  rw [eq] at lo
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (pow_pos hp 2)).mp lo), ?_⟩
  constructor
  · intro tight i hi
    by_cases same : p i = z
    · simp [same]
    have zero : ∑ i, r i = 0 := by rw [eq, tight, sub_self, zero_mul]
    have e := (Finset.sum_eq_zero_iff_of_nonneg pos).mp zero i (Finset.mem_univ i)
    rw [diff i same] at e
    have kill := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hi.ne'))
    unfold phaseKernel at kill
    have g := mul_geom_sum ((p i : ℂ)/(z:ℂ)) (n+1)
    rw [kill, mul_zero] at g
    exact sub_eq_zero.mp g.symm
  · intro grid
    have zero : ∑ i, r i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases e : p i = z
      · exact same i e
      rw [diff i e]
      rcases (hw.1 i).eq_or_lt with h|h
      · rw [← h, zero_mul]
      have ne : (p i : ℂ)/(z:ℂ) ≠ 1 := by
        intro eq
        exact e (Subtype.ext ((div_eq_one_iff_eq (by simp : (z:ℂ) ≠ 0)).mp eq))
      have g := mul_geom_sum ((p i : ℂ)/(z:ℂ)) (n+1)
      rw [grid i h, sub_self] at g
      have kill : phaseKernel z (n+1) (p i) = 0 :=
        (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr ne)
      simp [kill]
    rw [eq] at zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ hp.ne'))).symm

/-- Saturation at one phase fixes the aggregate mass at every phase. -/
theorem shear_mass_profile (hw : Prior w) (dom : MixedDom (shearFamily ∘ p) (1 : Space 2) n w)
    (z : Circle) (hz : phaseMass p w z = ((↑(n+1) : ℝ))⁻¹) (y : Circle) :
    phaseMass p w y = if ((y:ℂ)/(z:ℂ))^(n+1) = 1 then ((↑(n+1) : ℝ))⁻¹ else 0 := by
  classical
  have grid := (shear_mass p w hw dom z).2.mp hz
  split_ifs with h
  · apply (shear_mass p w hw dom y).2.mpr
    intro i hi
    rw [show (p i : ℂ)/(y:ℂ) = ((p i : ℂ)/(z:ℂ)) / ((y:ℂ)/(z:ℂ)) by
      rw [div_div_div_cancel_right₀ (by simp : (z:ℂ) ≠ 0)], div_pow, grid i hi, h, div_one]
  · unfold phaseMass
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with e
    · exact le_antisymm (le_of_not_gt fun hp => h (by simpa only [e] using grid i hp)) (hw.1 i)
    · rfl

end QuantumSpectral
