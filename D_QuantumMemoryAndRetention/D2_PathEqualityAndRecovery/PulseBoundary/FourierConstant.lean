import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.LinearAlgebra.Matrix.Hermitian

open AddCircle MeasureTheory Filter Topology
open scoped ComplexConjugate NNReal
namespace LieMemory

local notation "𝕋" => AddCircle (1 : ℝ)
local notation "μ" => (@haarAddCircle 1 inferInstance)

theorem circle_continuous_tests {f : 𝕋 → ℂ} (hf : Integrable f μ)
    (hz : ∀ n : ℤ, (∫ x, fourier n x * f x ∂μ) = 0) (g : C(𝕋, ℂ)) :
    (∫ x, g x * f x ∂μ) = 0 := by
  have hi (v : C(𝕋, ℂ)) : Integrable (fun x => v x * f x) μ := by
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
      hf.bdd_smul (φ := fun x => v x) ‖v‖ v.continuous.aestronglyMeasurable
        (ae_of_all _ v.norm_coe_le_norm)
  let L : C(𝕋, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun v => ∫ x, v x * f x ∂μ
    map_add' := by
      intro u v
      simp only [ContinuousMap.add_apply, add_mul]
      exact integral_add (hi u) (hi v)
    map_smul' := by
      intro c u
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
      exact integral_const_mul _ _ }
  have hb (v : C(𝕋, ℂ)) : ‖L v‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by
    change ‖∫ x, v x * f x ∂μ‖ ≤ _
    rw [mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul ‖v‖) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _)
  let K := L.mkContinuous _ hb
  have hspan : Submodule.span ℂ (Set.range (@fourier 1)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact hz n
  have htop := Submodule.topologicalClosure_minimal _ hspan K.isClosed_ker
  rw [span_fourier_closure_eq_top] at htop
  exact htop (Submodule.mem_top : g ∈ (⊤ : Submodule ℂ C(𝕋, ℂ)))

theorem circle_zero_of_continuous_tests {f : 𝕋 → ℂ} (hf : Integrable f μ)
    (hz : ∀ g : C(𝕋, ℂ), (∫ x, g x * f x ∂μ) = 0) : f =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf
  intro s hs
  let δ : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hδ : ∀ n, 0 < δ n := fun _ => Nat.one_div_pos_of_nat
  let v (n : ℕ) : C(𝕋, ℂ) :=
    ⟨fun x => ((thickenedIndicator (hδ n) s x : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) s).continuous)⟩
  have hlim : Tendsto (fun n => ∫ x, v n x * f x ∂μ) atTop (𝓝 (∫ x in s, f x ∂μ)) := by
    rw [← integral_indicator hs.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (v n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      hf.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      change ‖((thickenedIndicator (hδ n) s x : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδ n) s x
    · have H := thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat s
      rw [hs.closure_eq] at H
      have K := (Complex.continuous_ofReal.tendsto _).comp
        (NNReal.tendsto_coe.mpr (tendsto_pi_nhds.mp H x))
      by_cases hx : x ∈ s <;>
        simpa only [v, Function.comp_def, ContinuousMap.coe_mk, Set.indicator, ite_true, ite_false,
          hx, NNReal.coe_one, NNReal.coe_zero, Complex.ofReal_one,
          Complex.ofReal_zero, one_mul, zero_mul] using K.mul_const (f x)
  simp_rw [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem fourier_zero_ae {f : 𝕋 → ℂ} (hf : Integrable f μ)
    (hz : ∀ n : ℤ, (∫ x, fourier n x * f x ∂μ) = 0) : f =ᵐ[μ] 0 :=
  circle_zero_of_continuous_tests hf (circle_continuous_tests hf hz)

theorem fourier_constant {f : 𝕋 → ℂ} (hf : Integrable f μ)
    (hz : ∀ n : ℤ, n ≠ 0 → (∫ x, fourier n x * f x ∂μ) = 0) :
    f =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  let m := ∫ x, f x ∂μ
  have h : (fun x => f x - m) =ᵐ[μ] 0 := by
    apply fourier_zero_ae (hf.sub (integrable_const m))
    intro n
    simp only [Pi.sub_apply]
    by_cases hn : n = 0
    · subst n
      simp only [fourier_zero, one_mul]
      rw [integral_sub hf (integrable_const _)]
      simp [m]
    have hi : Integrable (fun x => fourier n x * f x) μ := by
      simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
        hf.bdd_smul (φ := fun x => @fourier 1 n x) 1 (fourier n).continuous.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [fourier_apply, Circle.norm_coe])
    have ho : (∫ x, fourier n x ∂μ) = 0 :=
      integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn zero_lt_one)
    simp only [mul_sub]
    rw [integral_sub hi (((fourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const m), hz n hn,
      integral_mul_const, ho, zero_mul, sub_zero]
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp hx

theorem fourier_cross_constant {f g : 𝕋 → ℂ} (hf : Integrable f μ)
    (hfg : ∀ᵐ x ∂μ, conj (g x) = f x)
    (hp : ∀ n : ℤ, 0 < n → (∫ x, fourier n x * f x ∂μ) = 0)
    (hq : ∀ n : ℤ, 0 < n → (∫ x, fourier n x * g x ∂μ) = 0) :
    f =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  apply fourier_constant hf
  intro n hn
  rcases lt_or_gt_of_ne hn with h | h
  · calc
      (∫ x, fourier n x * f x ∂μ) = ∫ x, conj (fourier (-n) x * g x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hfg] with x hx
        rw [map_mul, fourier_neg, starRingEnd_self_apply, hx]
      _ = 0 := by rw [integral_conj, hq _ (neg_pos.mpr h), map_zero]
  · exact hp _ h

theorem hermitian_fourier_constant {ι : Type*} [Finite ι] {F : 𝕋 → Matrix ι ι ℂ}
    (hf : ∀ i j, Integrable (fun x => F x i j) μ)
    (hm : ∀ᵐ x ∂μ, (F x).IsHermitian)
    (hp : ∀ i j, ∀ n : ℤ, 0 < n → (∫ x, fourier n x * F x i j ∂μ) = 0) :
    F =ᵐ[μ] fun _ => Matrix.of fun i j => ∫ x, F x i j ∂μ := by
  have h : ∀ᵐ x ∂μ, ∀ i j, F x i j = ∫ y, F y i j ∂μ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact fourier_cross_constant (g := fun x => F x j i) (hf i j)
      (hm.mono fun _ h => h.apply i j) (hp i j) (hp j i)
  filter_upwards [h] with x hx
  exact Matrix.ext fun i j => hx i j

theorem fourier_weighted_sum {ι : Type*} [Fintype ι] (p : ι → ℂ) (f : ι → 𝕋 → ℂ)
    (hi : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f i t ∂μ) = 0) :
    Integrable (fun t => ∑ i, p i * f i t) μ ∧
      (∀ n : ℤ, 0 < n → (∫ t, fourier n t * (∑ i, p i * f i t) ∂μ) = 0) := by
  constructor
  · exact integrable_finsetSum Finset.univ (f := fun i t => p i * f i t)
      (fun i _ => (hi i).const_mul (p i))
  intro n hn
  have H (i : ι) : Integrable (fun x => fourier n x * f i x) μ := by
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using
      (hi i).bdd_smul (φ := fun x => @fourier 1 n x) 1 (fourier n).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [fourier_apply, Circle.norm_coe])
  simp_rw [Finset.mul_sum, mul_left_comm (@fourier 1 n _) (p _)]
  rw [integral_finsetSum Finset.univ (f := fun i t => p i * (fourier n t * f i t))
    (fun i _ => (H i).const_mul (p i))]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hz i n hn, mul_zero]

theorem fourier_matrix_left {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (F : 𝕋 → Matrix (Fin d) (Fin d) ℂ)
    (hi : ∀ i j, Integrable (fun t => F t i j) μ)
    (hz : ∀ i j, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * F t i j ∂μ) = 0) :
    (∀ i j, Integrable (fun t => (P * F t) i j) μ) ∧
      (∀ i j, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * (P * F t) i j ∂μ) = 0) := by
  have H (i j : Fin d) := fourier_weighted_sum (P i) (fun k t => F t k j)
    (fun k => hi k j) (fun k => hz k j)
  simp only [Matrix.mul_apply]
  exact ⟨fun i j => (H i j).1, fun i j => (H i j).2⟩

theorem fourier_matrix_right {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (F : 𝕋 → Matrix (Fin d) (Fin d) ℂ)
    (hi : ∀ i j, Integrable (fun t => F t i j) μ)
    (hz : ∀ i j, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * F t i j ∂μ) = 0) :
    (∀ i j, Integrable (fun t => (F t * P) i j) μ) ∧
      (∀ i j, ∀ n : ℤ, 0 < n → (∫ t, fourier n t * (F t * P) i j ∂μ) = 0) := by
  have H (i j : Fin d) := fourier_weighted_sum (fun k => P k j) (fun k t => F t i k)
    (hi i) (hz i)
  simp only [Matrix.mul_apply, mul_comm (F _ _ _) (P _ _)]
  exact ⟨fun i j => (H i j).1, fun i j => (H i j).2⟩

end LieMemory
