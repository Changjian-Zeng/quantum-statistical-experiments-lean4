import GramRemainder

noncomputable section
namespace GramPreparation
open InnerProductSpace GroupSampling
open scoped InnerProductSpace ComplexOrder

variable {I D E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype D]

def columnOutput (A : D → I → E) (w : I → ℝ) : E →L[ℂ] E :=
  ∑ i, (w i : ℂ) • ∑ d, rankOne ℂ (A d i) (A d i)

def missingMass (A : D → I → E) (w : I → ℝ) : ℝ :=
  ∑ i, w i * (1 - ∑ d, ‖A d i‖^2)

theorem missing_nonneg {A : D → I → E} {w : I → ℝ}
    (h : SideBound A 1) (hw : ∀ i, 0 ≤ w i) : 0 ≤ missingMass A w := by
  classical
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr ?_)
  have q := h (fun j => if j = i then 1 else 0)
  have e (j : I) : ‖(if j = i then (1:ℂ) else 0)‖^2 = if j = i then (1:ℝ) else 0 := by
    by_cases hji : j = i <;> simp [hji]
  simpa [ite_smul,e] using q

variable [FiniteDimensional ℂ E]

def outputTrace : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun T := LinearMap.trace ℂ E T.toLinearMap
  map_add' T U := (LinearMap.trace ℂ E).map_add T.toLinearMap U.toLinearMap
  map_smul' z T := (LinearMap.trace ℂ E).map_smul z T.toLinearMap

theorem output_trace_one (x : E) :
    outputTrace (rankOne ℂ x x) = ((‖x‖^2 : ℝ) : ℂ) := by
  change LinearMap.trace ℂ E (rankOne ℂ x x).toLinearMap = _
  rw [trace_rankOne,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem output_trace_sum (v : I → E) :
    outputTrace (∑ i, rankOne ℂ (v i) (v i)) = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) := by
  rw [map_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => output_trace_one _

theorem output_trace_gap (A : D → I → E) (w : I → ℝ) {Y : E →L[ℂ] E}
    (tr : LinearMap.trace ℂ E Y.toLinearMap = 1) :
    outputTrace (((∑ i, w i : ℝ) : ℂ) • Y - columnOutput A w) = (missingMass A w : ℂ) := by
  change outputTrace Y = 1 at tr
  rw [map_sub,map_smul,tr,smul_eq_mul,mul_one,columnOutput,map_sum,Complex.ofReal_sum,
    ← Finset.sum_sub_distrib,missingMass,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,output_trace_sum (fun d => A d i),
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]

end GramPreparation
