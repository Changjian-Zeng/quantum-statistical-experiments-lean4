import AcoCMix
import AcoLinks
import QuantumCommon.Transport

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {p q : ℕ} {u v : ℝ}

theorem cat_exact (hu : 1 < u) (hv : 0 < v) (hp : p < q)
    (he : (p:ℝ)/q = Real.log v/Real.log u) :
    Exact (catRow u v q false) (catRow u v q true) := by
  refine exact_routing (catPlan hp) (fun _ _ _ => Equiv.refl Bool) catTag
    (cat_plan_nonneg hp) (cat_plan_total hp) (fun r => cat_row_zero u v r true) ?_
  intro r y a b
  rw [sum_eq_single_of_mem (catSwap hp y) (mem_univ _)]
  · simp only [catPlan,ite_true,Equiv.refl_apply,cat_row_value,cat_factor_swap hu hv hp he]
    exact cat_mix hp y a b _
  intro x _ hn
  simp [catPlan,hn]

theorem catalytic_upper (hu : 1 < u) (hv : 0 < v) (hq : 0 < q) (hp : p < q)
    (he : (p:ℝ)/q = Real.log v/Real.log u) :
    CatalyticDim (src u v) (tgt u v) q := by
  refine ⟨Fin q,inferInstance,inferInstance,catAux u q,Fintype.card_fin q,cat_aux_state u hq,
    fun i j => (cat_aux_range u hq i).trans (cat_aux_range u hq j).symm,?_⟩
  exact (common_relabel_iff (catShuffle q) (catShuffle q)
    (fun r => src u v r ⊗ₖ catAux u q r) (fun r => tgt u v r ⊗ₖ catAux u q r)).mpr
      (cat_exact hu hv hp he)

end ArithmeticCriticalObstruction

