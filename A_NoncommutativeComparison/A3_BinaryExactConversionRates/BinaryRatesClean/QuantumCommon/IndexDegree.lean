import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range

/-! Merge equal frequencies of finite exponential sums over the real axis. -/
noncomputable section
namespace QuantumCommon
variable {ι : Type} [Fintype ι]

/-- Total weight carried by a frequency in the image. -/
def indexWeight (w a : ι → ℝ) (x : Set.range a) : ℝ :=
  ∑ i : {i // Set.rangeFactorization a i = x}, w i

theorem indexWeight_pos (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (x : Set.range a) :
    0 < indexWeight w a x := by
  obtain ⟨i, hi⟩ := Set.rangeFactorization_surjective (f := a) x
  exact Finset.sum_pos (fun j _ => hw j) ⟨⟨i, hi⟩, Finset.mem_univ _⟩

theorem indexSum_eq_range (w a : ι → ℝ) (t : ℝ) :
    (∑ i, w i * Real.exp (a i * t)) =
      ∑ x : Set.range a, indexWeight w a x * Real.exp (x.val * t) := by
  rw [← Fintype.sum_fiberwise (Set.rangeFactorization a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [indexWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : a j = x.val := congrArg Subtype.val j.property
  rw [hj]

/-- Two different frequencies survive merging. The same representation works for every real argument. -/
theorem indexSum_merge (w a : ι → ℝ) (hw : ∀ i, 0 < w i) (ha : ∃ i j, a i ≠ a j) :
    ∃ m : ℕ, m ≤ Fintype.card ι ∧ 2 ≤ m ∧
      ∃ v b : Fin m → ℝ, (∀ i, 0 < v i) ∧ Function.Injective b ∧
        ∀ t : ℝ, (∑ i, w i * Real.exp (a i * t)) = ∑ i, v i * Real.exp (b i * t) := by
  let e := (Fintype.equivFin (Set.range a)).symm
  refine ⟨Fintype.card (Set.range a), Fintype.card_range_le a, ?_,
    indexWeight w a ∘ e, Subtype.val ∘ e, fun i => indexWeight_pos w a hw (e i),
    Subtype.val_injective.comp e.injective, ?_⟩
  · obtain ⟨i, j, hij⟩ := ha
    exact Fintype.one_lt_card_iff.mpr ⟨Set.rangeFactorization a i, Set.rangeFactorization a j,
      fun h => hij (congrArg Subtype.val h)⟩
  · intro t
    rw [indexSum_eq_range w a t]
    exact (e.sum_comp fun x => indexWeight w a x * Real.exp (x.val * t)).symm

end QuantumCommon
