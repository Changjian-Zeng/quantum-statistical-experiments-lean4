import PinRevSpanDefs

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

theorem length_square {I : Type} [Fintype I] (x : I → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖^2 := by
  rw [dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,mul_comm,← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [DecidableEq D] in
theorem pure_trace (A : Sq D) (x : D → ℂ) :
    (A * vecMulVec x (star x)).trace = star x ⬝ᵥ A *ᵥ x := by
  rw [Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem pure_action (A M : Sq D) (x : D → ℂ) :
    (Mᴴ * A * M * vecMulVec x (star x)).trace = star (M *ᵥ x) ⬝ᵥ A *ᵥ M *ᵥ x := by
  rw [pure_trace,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem masked (a : D → Prop) [DecidablePred a] (x : D → ℂ) :
    (star x ⬝ᵥ Matrix.diagonal (fun i => if a i then (1:ℂ) else 0) *ᵥ x).re =
      ∑ i, if a i then ‖x i‖^2 else 0 := by
  rw [dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,Matrix.mulVec_diagonal]
  by_cases h : a i
  · rw [ite_eq_left h,ite_eq_left h,one_mul,mul_comm,← starRingEnd_apply,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp [h]

theorem rotate_norm {x : D → ℂ} {W : Sq D} (e : Wᴴ * W = 1) :
    (star (W *ᵥ x) ⬝ᵥ W *ᵥ x).re = (star x ⬝ᵥ x).re := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

theorem paired_action (A : Sq D) (u v : D → ℂ) :
    (A ⊗ₖ A.map (starRingEnd ℂ)) *ᵥ paired u v = paired (A *ᵥ u) (A *ᵥ v) := by
  ext1 ⟨i,j⟩
  simp only [paired,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    Matrix.map_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] in
theorem pair_tail_sum (p : D → Prop) [DecidablePred p]
    (q : D × D → Prop) [DecidablePred q] (h : ∀ a : D × D, q a → p a.1 ∨ p a.2)
    (u v : D → ℂ) :
    (∑ a, if q a then ‖paired u v a‖^2 else 0) ≤
      (∑ i, if p i then ‖u i‖^2 else 0) * (star v ⬝ᵥ v).re +
      (star u ⬝ᵥ u).re * (∑ i, if p i then ‖v i‖^2 else 0) := by
  rw [length_square,length_square,Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [paired,norm_mul,RCLike.norm_conj,mul_pow]
  by_cases e : q (i,j)
  · rw [ite_eq_left e]
    rcases h (i,j) e with a|b
    · rw [ite_eq_left (show p i from a)]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [ite_eq_left (show p j from b)]
      exact le_add_of_nonneg_left (by split <;> positivity)
  rw [ite_eq_right e]
  split <;> split <;> positivity

end PinRev
#print axioms PinRev.length_square
#print axioms PinRev.pure_trace
#print axioms PinRev.pure_action
#print axioms PinRev.masked
#print axioms PinRev.rotate_norm
#print axioms PinRev.paired_action
#print axioms PinRev.pair_tail_sum