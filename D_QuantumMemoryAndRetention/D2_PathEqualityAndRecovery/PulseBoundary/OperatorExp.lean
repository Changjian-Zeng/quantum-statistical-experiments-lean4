import LineFamilies
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace LieMemory
open MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Matrix
variable {d : ℕ} {W : BoundaryCircle → Space d}
  {A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}

theorem operator_power_ae
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t) (v t))
    (v : BoundarySpace (Fiber d)) (n : ℕ) :
    ∀ᵐ t ∂circleLaw, (A^n) v t = onFiber (W t ^ n) (v t) := by
  induction n with
  | zero =>
    filter_upwards with t
    rw [pow_zero,pow_zero,onFiber,map_one]
    rfl
  | succ n ih =>
    filter_upwards [ih,hA ((A^n) v)] with t ht he
    rw [pow_succ',pow_succ',mul_apply_eq_comp,he,ht,onFiber,onFiber,onFiber,map_mul]
    rfl

theorem operator_exp_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (x : E) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ • (T^n) x) (exp T x) := by
  have e := (ContinuousLinearMap.apply ℂ E x).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℂ) T)
  simpa only [ContinuousLinearMap.apply_apply,_root_.smul_apply] using e

theorem fiber_exp_series (P : Space d) (x : Fiber d) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ • onFiber (P^n) x) (onFiber (exp P) x) := by
  let L : Space d →ₗ[ℂ] Fiber d :=
    { toFun := fun Q => onFiber Q x
      map_add' := by intro Q R; rw [onFiber,onFiber,onFiber,map_add]; rfl
      map_smul' := by intro r Q; rw [onFiber,onFiber,map_smul]; rfl }
  have h := L.toContinuousLinearMap.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) P)
  simp only [map_smul] at h
  exact h

theorem operator_exp_ae
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t) (v t))
    (v : BoundarySpace (Fiber d)) :
    ∀ᵐ t ∂circleLaw, exp A v t = onFiber (exp (W t)) (v t) := by
  let p := fun n : ℕ => (n.factorial:ℂ)⁻¹ • (A^n) v
  have e : ∀ᵐ t ∂circleLaw, ∀ n : ℕ,
      p n t = (n.factorial:ℂ)⁻¹ • onFiber (W t ^ n) (v t) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [operator_power_ae hA v n,Lp.coeFn_smul (n.factorial:ℂ)⁻¹ ((A^n) v)]
      with t ht hs
    unfold p
    rw [hs,Pi.smul_apply,ht]
  have s : ∀ᵐ t ∂circleLaw, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, p i) t = ∑ i ∈ Finset.range n, p i t :=
    ae_all_iff.mpr fun n => Lp.coeFn_fun_finsetSum _ _
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    (operator_exp_series A v).tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [e,s,h] with t ht he hl
  change Tendsto (fun n => (∑ i ∈ Finset.range (φ n), p i) t) atTop (𝓝 (exp A v t)) at hl
  simp only [he,ht] at hl
  exact tendsto_nhds_unique hl
    ((fiber_exp_series (W t) (v t)).tendsto_sum_nat.comp hφ.tendsto_atTop)

theorem operator_exp_transpose_ae
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t))
    (v : BoundarySpace (Fiber d)) :
    ∀ᵐ t ∂circleLaw, exp A v t = onFiber (exp (W t))ᵀ (v t) := by
  filter_upwards [operator_exp_ae (W := fun t => (W t)ᵀ) hA v] with t ht
  rw [ht,Matrix.exp_transpose]

end LieMemory
