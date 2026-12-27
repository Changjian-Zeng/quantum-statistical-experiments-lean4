import NcDimChannel
import NcCost

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory
variable {m g : ℕ} {D I O : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {M ρ : ℝ}

variable [Nonempty D]

theorem dim_cp_nu (hM : 1 ≤ M) (Φ : CPMap (Space m D I) (Space m D O))
    (hd : KrausDegree g Φ) (h : ∀ i, (Φ.krausSum i i).re ≤ 1) :
    Nu M (SuperMat m D I O Φ.toLinearMap) ≤
      (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        (DimSeries m g (DimRate (Fintype.card D) M))^2 := by
  obtain ⟨a⟩ : Nonempty D := inferInstance
  refine dim_super_pair a hM _ ?_ (dim_cp_vanish a Φ hd)
  intro x y
  exact dim_cp_norm Φ h (opPair m D O x).1 (opPair m D O x).2
    (opPair m D I y).1 (opPair m D I y).2

theorem dim_channel_nu (hM : 1 ≤ M) (Φ : CPTPMap (Space m D I) (Space m D O))
    (hd : KrausDegree g Φ.toCPMap) :
    Nu M (SuperMat m D I O Φ.toCPMap.toLinearMap) ≤
      (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        (DimSeries m g (DimRate (Fintype.card D) M))^2 := by
  refine dim_cp_nu hM Φ.toCPMap hd (fun i => ?_)
  rw [CPMap.krausSum,Φ.trace_preserving,Matrix.one_apply_eq,Complex.one_re]

open Real

theorem dim_cp_exp (hM : 1 ≤ M) (Φ : CPMap (Space m D I) (Space m D O))
    (hd : KrausDegree g Φ) (h : ∀ i, (Φ.krausSum i i).re ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2) (hg : (g:ℝ) ≤ m * ρ) :
    Nu M (SuperMat m D I O Φ.toLinearMap) ≤
      (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        exp (2*m*(binEntropy ρ + ρ * log (DimRate (Fintype.card D) M))) := by
  have hw := dim_scale_one _ (Fintype.card_pos (α := D)) hM
  refine (dim_cp_nu hM Φ hd h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_assoc (2:ℝ),two_mul,Real.exp_add,← sq]
  exact pow_le_pow_left₀ (dim_series_nonneg _ _ (zero_le_one.trans hw))
    (dim_entropy hw hr hr' hg) _

theorem dim_cp_log [Nonempty I] [Nonempty O] (hM : 1 ≤ M)
    (Φ : CPMap (Space m D I) (Space m D O))
    (hd : KrausDegree g Φ) (h : ∀ i, (Φ.krausSum i i).re ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/2) (hg : (g:ℝ) ≤ m * ρ) (hm : 0 < m) :
    log (Nu M (SuperMat m D I O Φ.toLinearMap)) / m ≤
      2 / m * log ((Fintype.card I:ℝ)*Fintype.card O) + 2 * binEntropy ρ +
        2*ρ*log (DimRate (Fintype.card D) M) := by
  have he := dim_cp_exp hM Φ hd h hr hr' hg
  have hm' : 0 < (m:ℝ) := by positivity
  have hi : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have ho : (1:ℝ) ≤ Fintype.card O := by exact_mod_cast Fintype.card_pos (α := O)
  have hw := dim_scale_one _ (Fintype.card_pos (α := D)) hM
  rcases (nu_nonneg hM (SuperMat m D I O Φ.toLinearMap)).eq_or_lt with hz | hz
  · rw [← hz,Real.log_zero,zero_div]
    have hh := Real.binEntropy_nonneg hr (by linarith only [hr'])
    have hh' := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hi ho)
    have hl := Real.log_nonneg hw
    positivity
  have hb := Real.log_le_log hz he
  rw [← mul_pow,Real.log_mul (by positivity) (exp_pos _).ne',Real.log_pow,Real.log_exp] at hb
  refine (div_le_iff₀ hm').mpr (hb.trans_eq ?_)
  push_cast
  field_simp
  ring

end NoncommutingTargetRates
