import QuantumCommon.PrefixOverhead
import QuantumCommon.ProductTight
import QuantumCommon.Distinction

namespace QuantumCommon
open QuantumCat

/-- Two requests with individual costs 2t+1 and t+1. In the first
experiment one catalyst of dimension 2t+1 works. In another experiment
with different lengths the same individual costs force the product. -/
theorem early_cost_contrast (t : ℕ) :
    (∃ d, ∃ X Y : Experiment 2 d, Realizes (delayedMultiples 1 (2*t+1)) X Y ∧
      RequestCost X Y 1 (2*t+1) ∧ RequestCost X Y 2 (t+1) ∧
      ∀ b, diagonalDimensionBound X Y (fun n => n = 1 ∨ n = 2) b ↔ 2*t+1 ≤ b) ∧
    (∃ S : AddSubmonoid ℕ, LengthPeriod S ((t+1)*(2*t+1)) 0 ∧
      ∃ d, ∃ X Y : Experiment 2 d, Realizes S X Y ∧
        ProductTight X Y (t+1) (2*t+1)) := by
  let S := delayedMultiples 1 (2*t+1)
  have hs : ∃ a ∈ S, 0 < a := (delayed_period 1 _ (by decide)).nontrivial
  have one : minCatDim S 1 = 2*t+1 := by
    unfold S
    rw [delayed_cost 1 _ (by decide) (by omega), one_mul]
  have two : minCatDim S 2 = t+1 := by
    apply le_antisymm
    · apply minCatDim_le_of_mul_mem (by omega : 0 < t+1)
      exact ⟨one_dvd _, .inr (by omega)⟩
    · have hp := minCatDim_pos hs 2
      have hm := (minCatDim_mul_mem hs 2).2
      change _ = 0 ∨ 1 * (2*t+1) ≤ minCatDim S 2 * 2 at hm
      omega
  constructor
  · obtain ⟨d,X,Y,r⟩ := realize_lengths S hs
    refine ⟨d,X,Y,r,one ▸ r.request_cost 1 (by decide),two ▸ r.request_cost 2 (by decide),?_⟩
    intro b
    rw [← one]
    exact (r.family_bound 1 b (by decide) (fun n => n = 1 ∨ n = 2) (.inl rfl)
      (fun m _ => ⟨m,0,S.zero_mem,by simp⟩)).1
  · apply product_tight _ _ (by omega) (by omega)
    change Nat.gcd (t+1) (2*t+1) = 1
    have a : Nat.gcd (t+1) (2*t+1) ∣ (t+1)*2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have u := Nat.dvd_sub a (Nat.gcd_dvd_right (t+1) (2*t+1))
    rw [show (t+1)*2-(2*t+1)=1 by omega] at u
    exact Nat.eq_one_of_dvd_one u

end QuantumCommon
