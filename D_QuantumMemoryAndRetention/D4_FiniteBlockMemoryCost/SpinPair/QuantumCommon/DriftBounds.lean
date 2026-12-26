import QuantumCommon.DriftMinimum

noncomputable section
namespace QuantumCommon

variable {G D : ℝ → ℝ} {a b r R μ N : ℝ}

theorem drift_quadratic_both (ha : |a-r| ≤ R) (hb : |b-r| ≤ R)
    (h : ∀ t, |t-r| ≤ R → HasDerivAt G (D t) t)
    (hd : ∀ t, |t-r| ≤ R → ∃ d, HasDerivAt D d t ∧ μ ≤ d ∧ d ≤ N)
    (he : D a = 0) :
    μ/2*(b-a)^2 ≤ G b-G a ∧ G b-G a ≤ N/2*(b-a)^2 := by
  constructor
  · apply drift_quadratic ha hb h _ he
    intro t ht
    obtain ⟨d,h',h₁,_⟩ := hd t ht
    exact ⟨d,h',h₁⟩
  · have hneg (t) (ht : |t-r| ≤ R) :
        ∃ d, HasDerivAt (fun x => -D x) d t ∧ -N ≤ d := by
      obtain ⟨d,h',_,h₂⟩ := hd t ht
      exact ⟨-d,h'.neg,neg_le_neg h₂⟩
    have hs := drift_quadratic (G := fun x => -G x) ha hb
      (fun t ht => (h t ht).neg) hneg (by simp [he])
    linarith only [hs]

end QuantumCommon
