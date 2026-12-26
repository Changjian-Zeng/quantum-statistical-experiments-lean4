import RowChoice
import RowSpectrum

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

def reduced (X Y : Table T) : Set ℝ :=
  {a | Y ∈ domain X ∧ ∃ f, Stable X f ∧ Kind X f ∧ f Y = a}

def localRate (X Y : Table T) : ℝ≥0∞ :=
  if Y ∈ domain X then (sSup (ENNReal.ofReal '' reduced X Y))⁻¹ else 0

def reducedRate [Fintype T] (X Y : Table T) : ℝ≥0∞ :=
  ⨅ j : Family (fun i => diagLaw (X.row i)),
    localRate (restrict X j.val) (restrict Y j.val)

theorem reduced_sub {Y : Table T} : reduced X Y ⊆ values X Y := by
  rintro _ ⟨hy,f,hf,_,rfl⟩
  exact ⟨hy,f,hf.toNormalized,rfl⟩

variable [Fintype T]

theorem exact_local (hx : shared X) (Y : Table T) : testRate X Y = localRate X Y := by
  by_cases hy : Y ∈ domain X
  · have ub : testRate X Y ≤ localRate X Y := by
      rw [testRate,localRate,ite_eq_left hy,ite_eq_left hy,ENNReal.inv_le_inv]
      exact sSup_le_sSup (Set.image_mono reduced_sub)
    by_cases hn : constant Y
    · rw [equal_output hx hy hn] at ub ⊢
      exact le_antisymm ub le_top
    obtain ⟨f,hf,hk,_,_,e⟩ := optimal_kind hx hy hn
    refine le_antisymm ub ?_
    rw [localRate,ite_eq_left hy,e,ENNReal.inv_le_inv]
    exact le_sSup (Set.mem_image_of_mem ENNReal.ofReal
      (show f Y ∈ reduced X Y from ⟨hy,f,hf,hk,rfl⟩))
  simp [testRate,localRate,hy]

theorem exact_rate (X Y : Table T) :
    CatalystCenterPetz.asymptoticRateOf (stochastic X.row Y.row) = reducedRate X Y := by
  rw [rate]
  exact iInf_congr fun j => exact_local (shared_restrict X j) _

theorem comparison_of_forms (hx : shared X) {Y : Table T}
    (h : Y ∈ domain X → ¬ constant Y →
      ∀ f, Stable X f → Kind X f → 0 < f Y →
        ∃ g, RowSpectrum.basic X g ∧ 0 < g X ∧ f Y ≤ g Y / g X) :
    RowSpectrum.Comparison X Y := by
  apply (RowSpectrum.comparison_iff hx).mpr
  by_cases hy : Y ∈ domain X
  · by_cases hn : constant Y
    · rw [equal_output hx hy hn,RowSpectrum.row_constant hx hy hn]
    obtain ⟨f,hf,hk,p,_,e⟩ := optimal_kind hx hy hn
    obtain ⟨g,hg,hp,le⟩ := h hy hn f hf hk p
    refine le_antisymm (RowSpectrum.rate_le_row hx) ?_
    rw [e,RowSpectrum.rowRate,ite_eq_left hy,ENNReal.inv_le_inv]
    exact (ENNReal.ofReal_le_ofReal le).trans
      (le_sSup (Set.mem_image_of_mem ENNReal.ofReal
        (show g Y / g X ∈ RowSpectrum.readings X Y from ⟨hy,g,hg,hp,rfl⟩)))
  simp [testRate,RowSpectrum.rowRate,hy]

end RowCompare

#print axioms RowCompare.reduced
#print axioms RowCompare.localRate
#print axioms RowCompare.reducedRate
#print axioms RowCompare.reduced_sub
#print axioms RowCompare.exact_local
#print axioms RowCompare.exact_rate
#print axioms RowCompare.comparison_of_forms
