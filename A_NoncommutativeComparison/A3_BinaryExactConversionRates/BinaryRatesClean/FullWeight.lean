import TargetSum
import FullWord

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory CircleLimits Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 900000

variable {L D : Type}

def doubled (G : L → Sq D) (k : L × L) : Sq (D × D) :=
  (G k.1)ᵀ ⊗ₖ G k.2

theorem doubled_pos {G : L → Sq D} (h : ∀ i, (G i).PosDef) (k : L × L) :
    (doubled G k).PosDef :=
  (h k.1).transpose.kronecker (h k.2)

theorem full_weight [Fintype L] [Fintype D] (p t : L → ℝ) (G : L → Sq D)
    (n : ℕ) (Q : Sq (Fin n → D)) :
    (Q * weightedSum p t G n * Qᴴ * weightedSum p t G n).trace.re =
      ∑ k : L × L, (p k.1 * p k.2) * (exp ((n:ℝ) * (t k.1 + t k.2)) *
        component (doubled G k) n (fullVec n Q)) := by
  have e : Q * weightedSum p t G n = ∑ i, Q * (tilted p t n i • tensorPowerMat (G i) n) := by
    rw [weightedSum,Matrix.mul_sum]
  rw [e,Matrix.sum_mul,Matrix.sum_mul,
    Matrix.trace_sum,Complex.re_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedSum,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,
    smul_eq_mul,component,doubled,full_trace,tilted,mul_add,Real.exp_add]
  ring

end TargetForms
#print axioms TargetForms.doubled
#print axioms TargetForms.doubled_pos
#print axioms TargetForms.full_weight