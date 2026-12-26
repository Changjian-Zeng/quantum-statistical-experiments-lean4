import LatticeReturn.ReturnError
import AuxiliaryRadius
import PowerMajorization.OrderBlackwell
import RowKernels

noncomputable section
namespace LatticeReturn
open Real Filter Matrix QuantumCommon AuxiliaryRadius FlagCriteria FlagCriteria.Radius BlockDiagMemory
open scoped Kronecker

namespace ReturnGrid
open PowerMajorization

variable {C D : Step} {J : ℝ}

def level (i : Fin 2) : ℝ := if i = 0 then 1/2 else -(1/2)

theorem word_sum_neg (E : Step) (n : ℕ) (L : ℤ) : ∑ x, word E (-(1/2)) n L x = 1 := by
  rw [Fintype.sum_prod_type]
  have q : ∑ i, exp ((-(1/2) : ℝ) * (label L i : ℝ)) / scale L = 1 := by
    rw [Fin.sum_univ_two,← add_div]
    simp only [label,ite_true,one_ne_zero,ite_false,Int.cast_neg,neg_mul,one_div,
      inv_mul_eq_div,mul_neg,neg_neg]
    rw [add_comm]
    exact div_self (scale_pos L).ne'
  simp only [word,← Finset.mul_sum,q,mul_one]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => E.I) (fun _ i => E.prob (-(1/2)) i)]
  simp [E.prob_sum]

def experiment (E : Step) (n : ℕ) (L : ℤ) : BinaryClassicalExp (Letter E n) where
  p := ⟨word E (1/2) n L,fun i => (word_pos E _ _ _ i).le,word_sum E n L⟩
  q := ⟨word E (-(1/2)) n L,fun i => (word_pos E _ _ _ i).le,word_sum_neg E n L⟩

theorem readout (E : Step) (n : ℕ) (L : ℤ) (t : ℝ) :
    overlap (PowerMajorization.law (flip (experiment E n L))) t =
      risk (word E (1/2) n L) (word E (-(1/2)) n L) t := by
  rw [overlap_law]
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

theorem kernel_of_integer (h : Contact C D J) {n m : ℕ} (hm : m ≤ n) {L : ℤ} (hl : 0 ≤ L)
    (cmp : ∀ j : ℤ, 0 ≤ j → j ≤ (m:ℤ)+L →
      C.S n L j ≤ exp (((n-m:ℕ):ℝ)*J) * D.S m L j) :
    RowLists.kernel (fun i => word C (level i) n L) (fun i => word D (level i) m L) := by
  have rel : Converts (flip (experiment C n L)) (flip (experiment D m L)) := by
    rw [blackwell]
    intro t
    rw [readout,readout]
    exact all_real (chart C n L) (chart D m L) (integer_risk h hm hl cmp) t
  obtain ⟨K,hq,hp⟩ := rel
  refine ⟨fun j i => K.entry i j,fun j i => K.nonneg i j,K.rows,fun i j => ?_⟩
  simp only [mul_comm (K.entry _ _)]
  fin_cases i
  · exact hp j
  exact hq j

theorem weight_formula (r : ℝ) (n : ℕ) (i j : Fin 2) :
    weights r n i j = exp (level i * (label (nearest (r*√(n:ℝ))) j : ℝ)) /
      scale (nearest (r*√(n:ℝ))) := by
  fin_cases i <;> fin_cases j <;>
    simp [weights,level,scale,label,tilt,bias,one_div,inv_mul_eq_div,add_comm]

theorem diag_tensor {I O : Type} [DecidableEq I] [DecidableEq O]
    (x : I → ℝ) (y : O → ℝ) :
    diagLaw x ⊗ₖ diagLaw y = diagLaw (fun ij : I × O => x ij.1 * y ij.2) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases h : i = u <;> by_cases k : j = v <;>
    simp [diagLaw,kroneckerMap_apply,h,k]

end ReturnGrid

open ReturnGrid

def Step.diagonal (E : Step) (i : Fin 2) : Matrix E.I E.I ℂ := diagLaw (E.prob (level i))

theorem Step.diagonal_state (E : Step) (i : Fin 2) : IsQuantumState (E.diagonal i) :=
  QuantumCommon.diagonal_state _ (fun j => (E.prob_pos _ j).le) (E.prob_sum _)

theorem Step.diagonal_words (E : Step) (N n : ℕ) (r : ℝ) (i : Fin 2) :
    tensorPowerMat (E.diagonal i) N ⊗ₖ classicalRegister (weights r n) i =
      diagLaw (word E (level i) N (nearest (r*√(n:ℝ)))) := by
  change tensorPowerMat (diagLaw (E.prob _)) N ⊗ₖ diagLaw (weights r n i) = _
  rw [show tensorPowerMat (diagLaw (E.prob (level i))) N =
      diagLaw (QuantumCommon.law (E.prob (level i)) N) from law_diag _ _,diag_tensor]
  congr 1
  funext x
  rw [weight_formula]
  rfl

end LatticeReturn
