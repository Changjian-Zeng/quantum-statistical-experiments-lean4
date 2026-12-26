import QuantumCommon.CrossCodec
import QuantumCommon.EdgeRateScalar

/-! Exact rates of binary experiments represented as ternary erasures.
The same closed threshold governs ordinary blocks and shared blocks,
including the floor-rounded endpoint at every input length. -/
namespace QuantumCommon
variable {x y p q : ℝ}

theorem cross_linear (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1) (h : min p q < 1) (n m : ℕ) :
    (plainBlocks (crossPair x y) (crossPair p q) n m ↔ (m:ℝ) ≤ crossSlope x y p q * n) ∧
    (sharedBlocks (crossPair x y) (crossPair p q) n m ↔ (m:ℝ) ≤ crossSlope x y p q * n) := by
  have b := cross_block_law hx hy hp hq n m
  have c := edge_joint_linear hx hy hp hq h n m
  exact ⟨b.1.trans c,b.2.trans c⟩

theorem cross_rate_max (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1) (h : min p q < 1) :
    IsGreatest (eventualRates (plainBlocks (crossPair x y) (crossPair p q))) (crossSlope x y p q) ∧
    IsGreatest (eventualRates (sharedBlocks (crossPair x y) (crossPair p q))) (crossSlope x y p q) := by
  have hn := crossSlope_nonneg hx hy hp hq h
  have g := cross_linear hx hy hp hq h
  exact ⟨linear_rate_max hn (fun n m => (g n m).1),linear_rate_max hn (fun n m => (g n m).2)⟩

theorem cross_free (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) (n m : ℕ) :
    plainBlocks (crossPair x y) (crossPair 1 1) n m ∧
    sharedBlocks (crossPair x y) (crossPair 1 1) n m := by
  have ho : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have b := cross_block_law hx hy ho ho n m
  have g : x^n ≤ (1:ℝ)^m ∧ y^n ≤ (1:ℝ)^m := by
    rw [one_pow]
    exact ⟨pow_le_one₀ hx.1.le hx.2,pow_le_one₀ hy.1.le hy.2⟩
  exact ⟨b.1.mpr g,b.2.mpr g⟩

theorem cross_free_rates (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    eventualRates (plainBlocks (crossPair x y) (crossPair 1 1)) = Set.Ici 0 ∧
    eventualRates (sharedBlocks (crossPair x y) (crossPair 1 1)) = Set.Ici 0 := by
  constructor
  · ext r
    exact ⟨fun h => h.1,fun h => ⟨h,0,fun n _ => (cross_free hx hy n _).1⟩⟩
  · ext r
    exact ⟨fun h => h.1,fun h => ⟨h,0,fun n _ => (cross_free hx hy n _).2⟩⟩

end QuantumCommon
