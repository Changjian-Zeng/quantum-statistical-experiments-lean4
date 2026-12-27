import NcCostSingle

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

theorem tensor_expansion (F : Fin m → Matrix (D × D) (D × D) ℂ)
    {ι : Fin m → Type} [∀ i, Fintype (ι i)]
    (c : ∀ i, ι i → ℂ) (a : ∀ i, ι i → Letter D)
    (hF : ∀ i, F i = ∑ j, c i j • LetterMat (a i j)) (o : O × O) (r : I × I) :
    SuperTensor F (Matrix.single o r 1) =
      ∑ w : ∀ i, ι i, (∏ i, c i (w i)) •
        AtomMat ((fun i => a i (w i)),o,r) := by
  ext x y
  simp only [of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hF]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [prod_mul_distrib]
  ring

theorem nu_tensor {M : ℝ} (h : 1 ≤ M)
    (F : Fin m → Matrix (D × D) (D × D) ℂ) (b : Fin m → ℝ)
    (hF : ∀ i, LetterCost M (F i) (b i)) (o : O × O) (r : I × I) :
    Nu M (SuperTensor F (Matrix.single o r 1)) ≤ ∏ i, b i := by
  unfold LetterCost at hF
  choose ι t c a hf hb using hF
  rw [tensor_expansion F c a hf o r]
  refine (nu_le_decomp h (fun w : ∀ i, ι i => ∏ i, c i (w i))
    (fun w => (fun i => a i (w i),o,r))).trans ?_
  have hp (i : Fin m) : 0 ≤ ∑ j, ‖c i j‖ * LetterWeight M (a i j) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (zero_le_one.trans (letter_weight_ge h _))
  refine le_trans ?_ (prod_le_prod₀ (fun i _ => hp i) (fun i _ => hb i))
  rw [Fintype.prod_sum]
  refine sum_le_sum fun w _ => ?_
  rw [norm_prod,prod_mul_distrib]

end NoncommutingTargetRates
