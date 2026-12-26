import QuantumCommon.EdgeRate

/-! Equal single-pair roots allow arbitrarily small nonzero conversion
rates in both directions. The obstruction persists for shared blocks. -/
namespace QuantumCommon
open Real
variable {x y : ℝ} {k : ℕ}

def crossIntegerLaw (x y : ℝ) (k : ℕ) : Prop :=
  (∀ n m, (plainBlocks (crossPair x y) (crossPair y x) n m ↔ k*m ≤ n) ∧
    (sharedBlocks (crossPair x y) (crossPair y x) n m ↔ k*m ≤ n)) ∧
  IsGreatest (eventualRates (plainBlocks (crossPair x y) (crossPair y x))) (1/(k:ℝ)) ∧
  IsGreatest (eventualRates (sharedBlocks (crossPair x y) (crossPair y x))) (1/(k:ℝ))

private theorem integer_law (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hk : 1 ≤ k) (he : crossSlope x y y x = 1/(k:ℝ)) : crossIntegerLaw x y k := by
  have h : min y x < 1 := (min_le_right _ _).trans_lt hx.2
  have ha : x ∈ Set.Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hb : y ∈ Set.Ioc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
  constructor
  · intro n m
    have b := cross_linear ha hb hb ha h n m
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
    have e : (m:ℝ) ≤ crossSlope x y y x * n ↔ k*m ≤ n := by
      rw [he, div_mul_eq_mul_div, one_mul, le_div_iff₀ hk', mul_comm]
      exact_mod_cast Iff.rfl
    exact ⟨b.1.trans e,b.2.trans e⟩
  · rw [← he]
    exact cross_rate_max ha hb hb ha h

theorem cross_integer (hx : x ∈ Set.Ioo (0:ℝ) 1) (hk : 1 ≤ k) :
    commonRoot (crossLeft x) (crossRight (x^k)) = x^k ∧
    commonRoot (crossLeft (x^k)) (crossRight x) = x^k ∧
    crossIntegerLaw x (x^k) k ∧ crossIntegerLaw (x^k) x k := by
  have hpow : x^k ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx.1.le hx.2.le hk
  have hy : x^k ∈ Set.Ioo (0:ℝ) 1 := ⟨pow_pos hx.1 k,hpow.trans_lt hx.2⟩
  have ha : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have hb : x^k ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2.le⟩
  refine ⟨(cross_root ha hb).trans (min_eq_right hpow),
    (cross_root hb ha).trans (min_eq_left hpow),integer_law hx hy hk ?_,integer_law hy hx hk ?_⟩
  all_goals
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₀ : (0:ℝ) < k := lt_of_lt_of_le zero_lt_one hk₁
    have hl := (Real.log_neg hx.1 hx.2).ne
    have he : log x / log (x^k) = 1/(k:ℝ) := by
      rw [Real.log_pow]
      field_simp
    have he' : log (x^k) / log x = (k:ℝ) := by
      rw [Real.log_pow, mul_div_cancel_right₀ _ hl]
    have ht : 1/(k:ℝ) ≤ (k:ℝ) := ((div_le_one hk₀).mpr hk₁).trans hk₁
    simp only [crossSlope, ite_eq_right hy.2.ne, ite_eq_right hx.2.ne, he, he']
    first | exact min_eq_left ht | exact min_eq_right ht

end QuantumCommon
