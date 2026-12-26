import QuantumSpectral.OrderLevel

namespace QuantumSpectral
open Filter

/-- The strict gap allows an intermediate threshold in the second coordinate.
The lower envelope may be empty, in which case its value is top. -/
theorem bottle_iff {α : ℕ → Type} (o : Bool) (d r : ℝ)
    (x y : (n : ℕ) → α n → ℝ) :
    (∃ u > d, ∃ v > r, Occ o (fun n =>
      ∀ i, scale u n * x n i ≤ 1 ∨ scale v n * y n i ≤ 1)) ↔
      ∃ q > r, (d : EReal) < level o (fun n => bottleneck n (x n) (y n) q) := by
  have positive : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  constructor
  · rintro ⟨u, du, v, rv, live⟩
    obtain ⟨q, rq, qv⟩ := exists_between rv
    refine ⟨q, rq, (level_iff o d _).mpr ⟨u, du, ?_⟩⟩
    refine (live.and_eventually positive).mono fun n hn => ?_
    refine le_iInf fun i => le_iInf fun hy => ?_
    rcases hn.1 i with hx | hit
    · exact (expo_iff hn.2 u _).mpr hx
    · exact False.elim ((not_le_of_gt (EReal.coe_lt_coe qv))
        (((expo_iff hn.2 v _).mpr hit).trans hy))
  · rintro ⟨q, rq, high⟩
    obtain ⟨u, du, live⟩ := (level_iff o d _).mp high
    refine ⟨u, du, q, rq, (live.and_eventually positive).mono fun n hn i => ?_⟩
    by_cases hy : expo n (y n i) ≤ (q : EReal)
    · exact Or.inl ((expo_iff hn.2 u _).mp
        (le_iInf_iff.mp (le_iInf_iff.mp hn.1 i) hy))
    · exact Or.inr ((expo_iff hn.2 q _).mp (le_of_not_ge hy))

end QuantumSpectral
