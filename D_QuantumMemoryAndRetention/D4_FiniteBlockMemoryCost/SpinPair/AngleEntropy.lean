import EntropyModel

noncomputable section
namespace AngleEntropy
open BinomialRatio

variable {h i j : ℕ} {c N : ℝ}

theorem norm_expansion (hc : 0 < c) (hn : 0 < N)
    (li : c*N ≤ (i:ℝ)) (hi : c*N ≤ (h:ℝ) - i)
    (lj : c*N ≤ (j:ℝ)) (hj : c*N ≤ (h:ℝ) - j) :
    let x := (i:ℝ) / h
    let y := (j:ℝ) / h
    0 < amplitude h x y ∧ 0 < normFactor h i j ∧
    ∃ r : ℝ, |r| ≤ (1/(8*c^3))/N^3 ∧
      normFactor h i j = amplitude h x y * Real.exp (h*(entropy y-entropy x)/2) * Real.exp r := by
  have p := mul_pos hc hn
  have a := p.trans_le li
  have b := sub_pos.mp (p.trans_le hi)
  have f := p.trans_le lj
  have g := sub_pos.mp (p.trans_le hj)
  have hh := a.trans b
  obtain ⟨pos,bound⟩ := norm_scaled hc hn li hi lj hj
  refine ⟨amplitude_pos h (div_pos a hh) ((div_lt_one hh).mpr b)
    (div_pos f hh) ((div_lt_one hh).mpr g),pos,_,bound,?_⟩
  rw [← model_exp hh a b f g,← Real.exp_add,add_sub_cancel,Real.exp_log pos]

theorem norm_log_error (hc : 0 < c) (hn : 0 < N)
    (li : c*N ≤ (i:ℝ)) (hi : c*N ≤ (h:ℝ) - i)
    (lj : c*N ≤ (j:ℝ)) (hj : c*N ≤ (h:ℝ) - j) :
    let x := (i:ℝ) / h
    let y := (j:ℝ) / h
    |Real.log (normFactor h i j) -
      (h*(entropy y-entropy x)/2 + Real.log (amplitude h x y))| ≤ (1/(8*c^3))/N^3 := by
  have p := mul_pos hc hn
  have a := p.trans_le li
  have b := sub_pos.mp (p.trans_le hi)
  have e := (norm_scaled hc hn li hi lj hj).2
  rw [model_log (a.trans b) a b (p.trans_le lj) (sub_pos.mp (p.trans_le hj))] at e
  exact e

end AngleEntropy