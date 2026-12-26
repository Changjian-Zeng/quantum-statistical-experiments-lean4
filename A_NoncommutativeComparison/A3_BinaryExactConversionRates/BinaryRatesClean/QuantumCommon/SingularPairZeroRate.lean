import QuantumCommon.SingularPairZero
import QuantumCommon.EdgeRate

/-! All floor-rounded rates for the three-letter erasure family.
A vanishing source overlap takes priority, including when both
source and target have disjoint supports. -/
noncomputable section
namespace QuantumCommon
variable {x y p q : ℝ}

theorem cross_source_zero_rates (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hz : x = 0 ∨ y = 0) :
    eventualRates (plainBlocks (crossPair x y) (crossPair p q)) = Set.Ici 0 ∧
    eventualRates (sharedBlocks (crossPair x y) (crossPair p q)) = Set.Ici 0 := by
  have h (n m : ℕ) (hn : 1 ≤ n) : plainBlocks (crossPair x y) (crossPair p q) n m := by
    apply cross_build_zero hx hy hp hq
    rcases hz with h | h
    · left
      rw [h,zero_pow (by omega : n ≠ 0)]
    · right
      rw [h,zero_pow (by omega : n ≠ 0)]
  constructor
  · ext r
    exact ⟨fun hr => hr.1, fun hr => ⟨hr,1,fun n hn => h n _ hn⟩⟩
  · ext r
    exact ⟨fun hr => hr.1, fun hr => ⟨hr,1,fun n hn => ordinary_shared (h n _ hn)⟩⟩

theorem cross_target_zero_blocks (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hz : p = 0 ∨ q = 0) (n m : ℕ) :
    (plainBlocks (crossPair x y) (crossPair p q) n m ↔ m = 0) ∧
    (sharedBlocks (crossPair x y) (crossPair p q) n m ↔ m = 0) := by
  have e := cross_block_law_all (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)
    (show y ∈ Set.Icc (0:ℝ) 1 from ⟨hy.1.le,hy.2⟩) hp hq n m
  have f : (x^n = 0 ∨ y^n = 0 ∨ (x^n ≤ p^m ∧ y^n ≤ q^m)) ↔ m = 0 := by
    have ax := pow_pos hx.1 n
    have ay := pow_pos hy.1 n
    constructor
    · rintro (h|h|⟨a,b⟩)
      · exact (ax.ne' h).elim
      · exact (ay.ne' h).elim
      by_contra hm
      rcases hz with h | h
      · rw [h,zero_pow hm] at a
        exact ax.not_ge a
      · rw [h,zero_pow hm] at b
        exact ay.not_ge b
    · intro h
      rw [h,pow_zero,pow_zero]
      exact Or.inr (Or.inr ⟨pow_le_one₀ hx.1.le hx.2,pow_le_one₀ hy.1.le hy.2⟩)
  exact ⟨e.1.trans f,e.2.trans f⟩

private theorem rate_interval {F : ℕ → ℕ → Prop} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n m, F n m ↔ (m:ℝ) ≤ a*n) : eventualRates F = Set.Icc 0 a := by
  ext r
  exact and_congr Iff.rfl (linear_eventual_iff ha h r)

private theorem rate_zero {F : ℕ → ℕ → Prop} (h : ∀ n m, F n m ↔ m = 0) :
    eventualRates F = {0} := by
  rw [← Set.Icc_self]
  apply rate_interval le_rfl
  intro n m
  rw [h]
  simp

theorem cross_target_zero_rates (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hz : p = 0 ∨ q = 0) :
    eventualRates (plainBlocks (crossPair x y) (crossPair p q)) = {0} ∧
    eventualRates (sharedBlocks (crossPair x y) (crossPair p q)) = {0} := by
  have e := cross_target_zero_blocks hx hy hp hq hz
  exact ⟨rate_zero fun n m => (e n m).1,rate_zero fun n m => (e n m).2⟩

def crossRateSet (x y p q : ℝ) : Set ℝ :=
  if x = 0 ∨ y = 0 then Set.Ici 0
  else if p = 1 ∧ q = 1 then Set.Ici 0
  else if p = 0 ∨ q = 0 then {0}
  else Set.Icc 0 (crossSlope x y p q)

theorem cross_rates_all (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    eventualRates (plainBlocks (crossPair x y) (crossPair p q)) = crossRateSet x y p q ∧
    eventualRates (sharedBlocks (crossPair x y) (crossPair p q)) = crossRateSet x y p q := by
  unfold crossRateSet
  by_cases hs : x = 0 ∨ y = 0
  · rw [ite_eq_left hs]
    exact cross_source_zero_rates hx hy hp hq hs
  rw [ite_eq_right hs]
  have hxy := not_or.mp hs
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxy.1),hx.2⟩
  have hy' : y ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hxy.2),hy.2⟩
  by_cases hf : p = 1 ∧ q = 1
  · rw [ite_eq_left hf,hf.1,hf.2]
    exact cross_free_rates hx' hy'
  rw [ite_eq_right hf]
  by_cases ht : p = 0 ∨ q = 0
  · rw [ite_eq_left ht]
    exact cross_target_zero_rates hx' hy' hp hq ht
  rw [ite_eq_right ht]
  have hpq := not_or.mp ht
  have hp' : p ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (Ne.symm hpq.1),hp.2⟩
  have hq' : q ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hq.1 (Ne.symm hpq.2),hq.2⟩
  have hmin : min p q < 1 := by
    by_contra! h
    exact hf ⟨le_antisymm hp.2 (le_min_iff.mp h).1,le_antisymm hq.2 (le_min_iff.mp h).2⟩
  have hn := crossSlope_nonneg hx' hy' hp' hq' hmin
  have e := cross_linear hx' hy' hp' hq' hmin
  exact ⟨rate_interval hn fun n m => (e n m).1,rate_interval hn fun n m => (e n m).2⟩

end QuantumCommon
