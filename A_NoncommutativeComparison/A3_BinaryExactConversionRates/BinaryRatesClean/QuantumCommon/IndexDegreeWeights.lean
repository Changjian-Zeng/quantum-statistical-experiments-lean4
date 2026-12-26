import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Vandermonde

/-! Recovery of the total weight at each real frequency from finitely many samples. -/
noncomputable section
namespace QuantumCommon
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem indexMoment_eq (w a : ι → ℝ) (s : Finset ℝ) (ha : ∀ i, a i ∈ s)
    (n : ℕ) :
    (∑ x ∈ s, (∑ i with a i = x, w i) * Real.exp x ^ n) =
      ∑ i, w i * Real.exp (a i * (n : ℝ)) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := a) (t := s)
    (fun i _ => ha i) (fun i => w i * Real.exp (a i * (n : ℝ))))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2, mul_comm x, Real.exp_nat_mul]

private theorem indexWeight_eq_zero (a : ι → ℝ) (w : ι → ℝ) (s : Finset ℝ)
    (ha : ∀ i, a i ∈ s) (x : ℝ) (hx : x ∉ s) :
    (∑ i with a i = x, w i) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  exact (hx ((Finset.mem_filter.mp hi).2 ▸ ha i)).elim

/-- A common finite frequency set of size n requires only the samples at 0 through n - 1.
The weights may have either sign and either family may omit a frequency. -/
theorem indexSum_weight_eq_of_samples (w a : ι → ℝ) (v b : κ → ℝ) (s : Finset ℝ)
    (ha : ∀ i, a i ∈ s) (hb : ∀ j, b j ∈ s)
    (h : ∀ n : ℕ, n < s.card →
      (∑ i, w i * Real.exp (a i * (n : ℝ))) = ∑ j, v j * Real.exp (b j * (n : ℝ)))
    (x : ℝ) : (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
  by_cases hx : x ∈ s
  · let e := s.equivFin.symm
    let d : ℝ → ℝ := fun y => (∑ i with a i = y, w i) - ∑ j with b j = y, v j
    have hd : (fun i => d (e i)) = (0 : Fin s.card → ℝ) := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
        (Real.exp_injective.comp (Subtype.val_injective.comp e.injective)) ?_
      intro k
      refine (e.sum_comp fun y => d y * Real.exp y ^ k.val).trans ?_
      refine (s.sum_attach fun y => d y * Real.exp y ^ k.val).trans ?_
      simp only [d, sub_mul, Finset.sum_sub_distrib]
      rw [indexMoment_eq w a s ha, indexMoment_eq v b s hb, h k.val k.isLt, sub_self]
    have hz := congrFun hd (e.symm ⟨x, hx⟩)
    simpa only [e.apply_symm_apply, Pi.zero_apply, d, sub_eq_zero] using hz
  · rw [indexWeight_eq_zero a w s ha x hx, indexWeight_eq_zero b v s hb x hx]

/-- Equality on the real axis identifies each aggregate weight, even with repeated frequencies. -/
theorem indexSum_weight_eq (w a : ι → ℝ) (v b : κ → ℝ)
    (h : ∀ t : ℝ, (∑ i, w i * Real.exp (a i * t)) = ∑ j, v j * Real.exp (b j * t))
    (x : ℝ) : (∑ i with a i = x, w i) = ∑ j with b j = x, v j :=
  indexSum_weight_eq_of_samples w a v b (Finset.univ.image a ∪ Finset.univ.image b)
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    (fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))
    (fun n _ => h n) x

end QuantumCommon
