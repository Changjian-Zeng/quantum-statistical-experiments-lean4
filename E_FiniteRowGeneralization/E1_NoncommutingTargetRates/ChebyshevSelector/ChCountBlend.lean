import ChCountWeights

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D V : Type*} [AddCommGroup V] [Module ℝ V] {m K N : ℕ} {b η r : ℝ}

theorem count_blend_one (hN : N ≠ 0) (hη : 0 < η) (b t : ℝ) (w : ℝ[X]) (E A : V) :
    (CountPlus N b η w).eval t • (E + η • (exp b)⁻¹ • A) +
    (CountMinus N b η w).eval t • (E - η • (exp b)⁻¹ • A) =
    (N:ℝ)⁻¹ • E - w.eval t • A := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have hc : ((CountPlus N b η w).eval t - (CountMinus N b η w).eval t) *
      (η * (exp b)⁻¹) = -w.eval t := by
    have he := exp_pos b
    simp only [eval_mul,eval_C,eval_one,eval_add,eval_sub]
    field_simp
    ring
  have hs := congrArg (Polynomial.eval t) (count_weight_sum N b η w)
  rw [eval_add,eval_C] at hs
  rw [smul_add,smul_sub,add_sub_assoc',add_right_comm,add_sub_assoc,← add_smul]
  rw [hs,← sub_smul,smul_smul η,smul_smul,hc,neg_smul,← sub_eq_add_neg]

theorem count_blend (s : Finset D) (hη : 0 < η) (b t : ℝ) (w : D → ℝ[X])
    (E : V) (A : D → V) :
    (CountRest s.card).eval t • E +
      (∑ i ∈ s, ((CountPlus s.card b η (w i)).eval t • (E + η • (exp b)⁻¹ • A i) +
        (CountMinus s.card b η (w i)).eval t • (E - η • (exp b)⁻¹ • A i))) =
      E - ∑ i ∈ s, (w i).eval t • A i := by
  by_cases hs : s.card = 0
  · simp [card_eq_zero.mp hs]
  simp only [ite_eq_right hs,eval_zero,zero_smul,zero_add,count_blend_one hs hη,
    sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hs),one_smul]

structure CountConvex (s : Finset D) (K m : ℕ) (b η : ℝ) (w : D → ℝ[X]) : Prop where
  rest : ∀ t : ℝ, 0 ≤ (CountRest s.card).eval t
  pos : ∀ i ∈ s, ∀ t ∈ Set.Icc (K:ℝ) m,
    0 ≤ (CountPlus s.card b η (w i)).eval t ∧ 0 ≤ (CountMinus s.card b η (w i)).eval t
  norm : CountRest s.card + ∑ i ∈ s,
    (CountPlus s.card b η (w i) + CountMinus s.card b η (w i)) = 1
  deg : ∀ i ∈ s, (CountPlus s.card b η (w i)).natDegree ≤ (w i).natDegree ∧
    (CountMinus s.card b η (w i)).natDegree ≤ (w i).natDegree

theorem count_convex (s : Finset D) (w : D → ℝ[X]) (hK : 0 < K) (hm : K ≤ m)
    (hN : s.card ≤ 3^K) (hb : b ≤ K) (hr : r ≤ 1)
    (hw : ∀ i ∈ s, ∀ t : ℝ, K ≤ t → t ≤ m → |(w i).eval t| ≤
      2 * exp (-19 * K * ScaleLog m K)) :
    CountConvex s K m b (exp (-r * K / 8)) w := by
  refine ⟨?_,fun i hi => count_pos hK hm hN hb hr (hw i hi),count_weights s _ _ _,
    fun i _ => count_deg _ _ _ (w i)⟩
  intro t
  dsimp only
  split <;> simp

end ChebyshevSelector
