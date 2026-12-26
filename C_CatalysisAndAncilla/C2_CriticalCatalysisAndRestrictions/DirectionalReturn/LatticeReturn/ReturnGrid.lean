import LatticeReturn.Core

noncomputable section
namespace LatticeReturn
namespace ReturnGrid
open Real

variable {I O : Type} [Fintype I] [Fintype O]

abbrev risk (P Q : I → ℝ) (b : ℝ) := ∑ i, min (P i) (exp b * Q i)

def Chart (P Q : I → ℝ) : Prop :=
  ∀ i, 0 ≤ Q i ∧ ∃ k : ℤ, P i = exp (k:ℝ) * Q i

theorem interpolation {P Q : I → ℝ} (h : Chart P Q) (j : ℤ) (t : ℝ)
    (a : j ≤ t) (b : t ≤ (j:ℝ)+1) :
    (exp ((j:ℝ)+1) - exp (j:ℝ)) * risk P Q t =
      (exp ((j:ℝ)+1)-exp t) * risk P Q j +
      (exp t-exp (j:ℝ)) * risk P Q ((j:ℝ)+1) := by
  unfold risk
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hn,k,hk⟩ := h i
  have up (z : ℝ) (hz : (k:ℝ) ≤ z) : min (P i) (exp z * Q i) = P i :=
    min_eq_left (hk.trans_le (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz) hn))
  have low (z : ℝ) (hz : z ≤ (k:ℝ)) : min (P i) (exp z * Q i) = exp z * Q i :=
    min_eq_right ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz) hn).trans_eq hk.symm)
  rcases le_or_gt k j with le|gt
  · have le' : (k:ℝ) ≤ j := by exact_mod_cast le
    rw [up _ (le'.trans a),up _ le',up _ (le'.trans (a.trans b))]
    ring
  have gt' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
  rw [low _ (b.trans gt'),low _ (a.trans (b.trans gt')),low _ gt']
  ring

theorem all_real {P Q : I → ℝ} {R S : O → ℝ} (h : Chart P Q) (g : Chart R S)
    (cmp : ∀ j : ℤ, risk P Q j ≤ risk R S j) (t : ℝ) : risk P Q t ≤ risk R S t := by
  let j := ⌊t⌋
  have a : (j:ℝ) ≤ t := Int.floor_le t
  have b : t ≤ (j:ℝ)+1 := (Int.lt_floor_add_one t).le
  have le : 0 < exp ((j:ℝ)+1) - exp (j:ℝ) :=
    sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  apply (mul_le_mul_iff_right₀ le).mp
  rw [interpolation h j t a b,interpolation g j t a b]
  have next : risk P Q ((j:ℝ)+1) ≤ risk R S ((j:ℝ)+1) := by
    simpa only [Int.cast_add,Int.cast_one] using cmp (j+1)
  exact add_le_add (mul_le_mul_of_nonneg_left (cmp j) (sub_nonneg.mpr (exp_le_exp.mpr b)))
    (mul_le_mul_of_nonneg_left next (sub_nonneg.mpr (exp_le_exp.mpr a)))

theorem risk_bound {P : I → ℝ} (h : ∑ i, P i = 1) (Q : I → ℝ) (b : ℝ) :
    risk P Q b ≤ 1 := (Finset.sum_le_sum (fun i _ => min_le_left (P i) (exp b * Q i))).trans_eq h

theorem risk_full {P Q : I → ℝ} (h : ∑ i, P i = 1) {b : ℝ}
    (g : ∀ i, P i ≤ exp b * Q i) : risk P Q b = 1 := by
  simpa only [risk,min_eq_left (g _)] using h

theorem reflect (E : Step) (n : ℕ) (a : ℤ) : E.W n (-a) = E.W n a := by
  let σ := Equiv.arrowCongr (Equiv.refl (Fin n)) E.symm
  have val (w : Fin n → E.I) : E.value (σ w) = -E.value w := by
    simp only [Step.value,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => E.symm_l _
  unfold Step.W
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have p (j : Fin n) : E.p (σ w j) = E.p (w j) := E.symm_p _
  simp only [val,p,Int.cast_neg,neg_sub_neg,abs_sub_comm (a:ℝ)]

theorem reflect_pair (E : Step) (n : ℕ) (L j : ℤ) : E.S n L (-j) = E.S n L j := by
  rw [Step.S,Step.S,show -j-L = -(j+L) by ring,show -j+L = -(j-L) by ring,
    reflect,reflect,add_comm]

end ReturnGrid
end LatticeReturn
