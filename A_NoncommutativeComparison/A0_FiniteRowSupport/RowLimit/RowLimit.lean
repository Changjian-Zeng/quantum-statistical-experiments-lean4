import RowOptimum
import RowTail

noncomputable section
namespace RowLimit
open QuantumCommon RowLists ListSpectrum RowCompare RowSpectrum CatalystCenterPetz
open scoped ENNReal Classical
set_option maxHeartbeats 2100000
variable {T : Type} [Fintype T] {X Y : Table T}

open Filter

theorem local_cases (hx : shared X) (Y : Table T) :
    (Y ∉ domain X ∧ rowRate X Y = 0) ∨
    (Y ∈ domain X ∧ constant Y ∧ rowRate X Y = ∞) ∨
    (Y ∈ domain X ∧ ¬ constant Y ∧ 0 < rowRate X Y ∧ rowRate X Y < ∞ ∧
      ∃ g, basic X g ∧ 0 < g X ∧ 0 < g Y / g X ∧
        IsGreatest (readings X Y) (g Y / g X) ∧
        rowRate X Y = (ENNReal.ofReal (g Y / g X))⁻¹) := by
  by_cases hy : Y ∈ domain X
  · by_cases hn : constant Y
    · exact .inr (.inl ⟨hy,hn,row_constant hx hy hn⟩)
    obtain ⟨g,hg,hp,h,m,_,e⟩ := attain_reading hx hy hn
    exact .inr (.inr ⟨hy,hn,row_positive hx hy,row_finite hx hy hn,
      g,hg,hp,h,m,(equal_rate hx Y).symm.trans e⟩)
  exact .inl ⟨hy,by simp [rowRate,hy]⟩

theorem strict_tail (hx : shared X) (hy : Y ∈ domain X) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ g, basic X g → 0 < g X → m * g Y < n * g X) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) := by
  apply RowTail.strict_comparison_tail hx hy (strict hx Y) _ hn hm h
  intro e
  obtain ⟨_,_,_,_,a,_⟩ := attain_reading hx hy e
  exact ⟨_,a⟩

theorem below {r : ℝ} (h : ENNReal.ofReal r < rowFormula X Y) :
    ∀ᶠ n : ℕ in atTop, stochastic X.row Y.row n ⌊r*n⌋₊ :=
  RowTail.ordinary_floor (h.trans_eq (ordinary X Y).symm)

theorem multiple {m n : ℕ} (hn : 0 < n) (h : ENNReal.ofReal ((m:ℝ)/n) < rowFormula X Y) :
    ∀ᶠ k : ℕ in atTop, stochastic X.row Y.row (k*n) (k*m) :=
  RowTail.multiples_of_floor hn (below h)

theorem minimizing (Y : Table T) (a : X.I) :
    ∃ j : Family (fun t => diagLaw (X.row t)),
      asymptoticRateOf (stochastic X.row Y.row) =
        rowRate (restrict X j.val) (restrict Y j.val) := by
  obtain ⟨l,_⟩ := RowLists.extend ((letters_iff X.row (letters X.row a)).mpr ⟨a,Set.Subset.rfl⟩)
  let R := fun j : Family (fun t => diagLaw (X.row t)) =>
    rowRate (restrict X j.val) (restrict Y j.val)
  obtain ⟨j,_,b⟩ := Finset.exists_min_image Finset.univ R ⟨l,Finset.mem_univ _⟩
  rw [ordinary]
  exact ⟨j,le_antisymm (iInf_le R j) (le_iInf fun i => b i (Finset.mem_univ _))⟩

theorem minimum [Nonempty T] (X Y : Table T) :
    ∃ j : Family (fun t => diagLaw (X.row t)),
      asymptoticRateOf (stochastic X.row Y.row) =
        rowRate (restrict X j.val) (restrict Y j.val) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty T)
  obtain ⟨a,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((X.norm i).trans_ne one_ne_zero)
  exact minimizing Y a

end RowLimit

#print axioms RowLimit.local_cases
#print axioms RowLimit.strict_tail
#print axioms RowLimit.below
#print axioms RowLimit.multiple
#print axioms RowLimit.minimizing
#print axioms RowLimit.minimum