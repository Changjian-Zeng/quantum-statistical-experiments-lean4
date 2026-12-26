import SymmetricReturn.ChannelRows

noncomputable section
namespace SymmetricReturn
open Real LatticeReturn LatticeReturn.ReturnGrid AuxiliaryRadius QuantumCommon BlockDiagMemory
open scoped Kronecker

variable {m n d : ℕ} {C D : Step} {J A : ℝ} (P : Profile m)

namespace Profile

theorem end_risk (h : Contact C D J) (hb : P.bound A) (N : ℕ) {j : ℤ}
    (hj : (N:ℝ) + (A * √(n:ℝ)+1) ≤ (j:ℝ)) :
    risk (P.joint D n N 0) (P.joint D n N 1) j = 1 := by
  apply risk_full (P.joint_sum D n N 0)
  intro x
  have he : (P.shift n x.2 : ℝ) - P.y x.2 * √(n:ℝ) ≤ 1/2 :=
    (abs_le.mp (nearest_error _)).2
  have hp := mul_le_mul_of_nonneg_right (abs_le.mp (hb x.2)).2 (sqrt_nonneg (n:ℝ))
  have le : (D.value x.1 : ℝ) ≤ N := by exact_mod_cast ReturnGrid.value_bound D h.target N x.1
  rw [P.joint_ratio]
  apply mul_le_mul_of_nonneg_right _ (P.joint_nonneg _ _ _ _ _)
  rw [Real.exp_le_exp,Int.cast_add]
  linarith

theorem risk_of_tests (h : Contact C D J) (hb : P.bound A) (hd : d ≤ n)
    (ht : P.tests C D J A d n) (j : ℤ) :
    risk (P.joint C n n 0) (P.joint C n n 1) j ≤
      risk (P.joint D n (n-d) 0) (P.joint D n (n-d) 1) j := by
  have factor (a : ℤ) :
      (risk (P.joint C n n 0) (P.joint C n n 1) a ≤
        risk (P.joint D n (n-d) 0) (P.joint D n (n-d) 1) a) ↔
        P.sumAt C n n a ≤ exp ((d:ℝ)*J) * P.sumAt D n (n-d) a := by
    rw [P.joint_error C h.left,P.joint_error D h.right]
    have e : exp (-((n-d:ℕ):ℝ)*J+(a:ℝ)/2) / partition P.p (lattice P.y n) =
        exp (-(n:ℝ)*J+(a:ℝ)/2) / partition P.p (lattice P.y n) * exp ((d:ℝ)*J) := by
      rw [div_mul_eq_mul_div,← exp_add,Nat.cast_sub hd]
      congr 2
      ring
    rw [e,mul_assoc,mul_le_mul_iff_right₀
      (div_pos (exp_pos _) (partition_pos P.nonneg P.total _))]
  have pos (a : ℤ) (ha : 0 ≤ a) :
      P.sumAt C n n a ≤ exp ((d:ℝ)*J) * P.sumAt D n (n-d) a := by
    rcases le_total (a:ℝ) (((n-d:ℕ):ℝ) + (A * √(n:ℝ)+1)) with le|le
    · exact ht a ha le
    rw [← factor,P.end_risk h hb _ le]
    exact risk_bound (P.joint_sum C n n 0) _ _
  rw [factor]
  rcases le_total 0 j with hj|hj
  · exact pos j hj
  have r := pos (-j) (by omega)
  rwa [P.sumAt_neg,P.sumAt_neg] at r

open PowerMajorization

def paired (E : Step) (n N : ℕ) : BinaryClassicalExp ((Fin N → E.I) × Fin m) where
  p := ⟨P.joint E n N 0,P.joint_nonneg E n N 0,P.joint_sum E n N 0⟩
  q := ⟨P.joint E n N 1,P.joint_nonneg E n N 1,P.joint_sum E n N 1⟩

theorem readout (E : Step) (n N : ℕ) (t : ℝ) :
    overlap (PowerMajorization.law (PowerMajorization.flip (P.paired E n N))) t =
      risk (P.joint E n N 0) (P.joint E n N 1) t := by
  rw [overlap_law]
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

theorem kernel_of_tests (h : Contact C D J) (hb : P.bound A) (hd : d ≤ n)
    (ht : P.tests C D J A d n) :
    RowLists.kernel (P.joint C n n) (P.joint D n (n-d)) := by
  have rel : Converts (PowerMajorization.flip (P.paired C n n))
      (PowerMajorization.flip (P.paired D n (n-d))) := by
    rw [blackwell]
    intro t
    rw [P.readout,P.readout]
    exact all_real (P.joint_chart C n n) (P.joint_chart D n (n-d))
      (P.risk_of_tests h hb hd ht) t
  obtain ⟨K,hq,hp⟩ := rel
  refine ⟨fun j i => K.entry i j,fun j i => K.nonneg i j,K.rows,fun i j => ?_⟩
  simp only [mul_comm (K.entry _ _)]
  fin_cases i
  · exact hp j
  exact hq j

theorem physical_words (E : Step) (n N : ℕ) (i : Fin 2) :
    tensorPowerMat (E.diagonal i) N ⊗ₖ P.aux n i = diagLaw (P.joint E n N i) := by
  change tensorPowerMat (diagLaw (E.prob _)) N ⊗ₖ diagLaw (P.rows n i) = _
  rw [show tensorPowerMat (diagLaw (E.prob (level i))) N =
      diagLaw (QuantumCommon.law (E.prob (level i)) N) from law_diag _ _,diag_tensor]
  rfl

end Profile

theorem channel_of_tests (h : Contact C D J) (hb : P.bound A) (hd : d ≤ n)
    (ht : P.tests C D J A d n) :
    fixedBlocks C.diagonal D.diagonal (P.aux n) n (n-d) := by
  unfold fixedBlocks
  simp only [P.physical_words]
  exact (RowLists.kernel_iff _ _).mpr (P.kernel_of_tests h hb hd ht)

end SymmetricReturn
