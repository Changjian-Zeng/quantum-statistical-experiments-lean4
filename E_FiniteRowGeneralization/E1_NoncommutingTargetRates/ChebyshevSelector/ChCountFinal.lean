import ChCountFamily

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D V : Type*} [DecidableEq D] [AddCommGroup V] [Module ℝ V]
  {m K L g : ℕ} {c : ℕ → ℝ[X]} {w : ℕ → ℕ → ℝ[X]} {b r : ℝ}
  {I U : Finset D}

scoped notation "CountMix" => (fun {D : Type _} {V : Type _} [AddCommGroup V] [Module ℝ V]
    (s : Finset D) (b η t : ℝ) (w : D → ℝ[X]) (E : V) (A : D → V) =>
    Polynomial.eval t (CountRest (Finset.card s)) • E +
      (∑ i ∈ s, (Polynomial.eval t (CountPlus (Finset.card s) b η (w i)) • (E + η • (Real.exp b)⁻¹ • A i) +
        Polynomial.eval t (CountMinus (Finset.card s) b η (w i)) • (E - η • (Real.exp b)⁻¹ • A i))))

omit [DecidableEq D] in
theorem Selector.count_first (h : Selector m K L c) (U : Finset D) (E : V) :
    (∑ s ∈ range (L+1), ∑ _S ∈ U.powersetCard s,
      ((SelectP m K).eval (U.card:ℝ) * (c s).eval (U.card:ℝ)) • E) =
      (SelectP m K).eval (U.card:ℝ) • E := by
  have he := congrArg (Polynomial.eval (U.card:ℝ)) h.total
  rw [eval_finsetSum,eval_one] at he
  have hf : (∑ s ∈ range (L+1), (U.card.choose s : ℝ) * (c s).eval (U.card:ℝ)) = 1 := by
    rw [← he]
    exact sum_congr rfl fun s _ => by rw [eval_mul,bin_nat]
  simp only [sum_const,card_powersetCard,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← sum_smul]
  simp_rw [mul_left_comm (↑(U.card.choose _) : ℝ)]
  rw [← mul_sum,hf,mul_one]

theorem CountFamily.balance (h : CountFamily m K L g c w) (hi : I.card = m) (hu : U ⊆ I)
    (b r : ℝ) (A : Finset D × Finset D → V) (E : V) :
    ((∑ s ∈ range (L+1), ∑ _S ∈ U.powersetCard s,
        ((SelectP m K).eval (U.card:ℝ) * (c s).eval (U.card:ℝ)) • E) +
      ∑ d ∈ countPairs I L g, if d.1 ∪ d.2 ⊆ U then
        ((SelectP m K).eval (U.card:ℝ) * (c d.1.card).eval (U.card:ℝ)) • A d else 0) +
      (m.choose K : ℝ)⁻¹ • (∑ J ∈ U.powersetCard K,
        CountMix (countPairs J L g) b (exp (-r * K / 8)) U.card
          (fun d => w d.1.card d.2.card) E A) = E := by
  subst m
  rw [h.sel.count_first U E]
  have hj (J : Finset D) :
      CountMix (countPairs J L g) b (exp (-r * K / 8)) U.card
        (fun d => w d.1.card d.2.card) E A =
      E - ∑ d ∈ countPairs J L g, (w d.1.card d.2.card).eval (U.card:ℝ) • A d :=
    count_blend (countPairs J L g) (exp_pos _) b _ (fun d => w d.1.card d.2.card) E A
  simp_rw [hj]
  refine count_total hu (by have := h.size; omega) h.gap
    (fun t => (SelectP I.card K).eval (t:ℝ)) (fun s t => (c s).eval (t:ℝ))
    (fun s q t => (w s q).eval (t:ℝ)) ?_ h.law A E
  rw [eval_sub,eval_one,eval_mul,eval_C,bin_nat,div_eq_inv_mul]

end ChebyshevSelector
