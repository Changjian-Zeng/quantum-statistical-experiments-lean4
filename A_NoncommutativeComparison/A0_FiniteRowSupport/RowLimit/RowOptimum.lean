import RowMaximum
import RowTransform

noncomputable section
namespace RowLimit
open QuantumCommon RowLists ListSpectrum RowCompare RowSpectrum CatalystCenterPetz
open scoped ENNReal Classical
set_option maxHeartbeats 2100000
variable {T : Type} [Fintype T] {X Y : Table T}

theorem attain_reading (hx : shared X) (hy : Y ∈ domain X) (hn : ¬ constant Y) :
    ∃ g, basic X g ∧ 0 < g X ∧ 0 < g Y / g X ∧
      IsGreatest (readings X Y) (g Y / g X) ∧ IsGreatest (values X Y) (g Y / g X) ∧
      testRate X Y = (ENNReal.ofReal (g Y / g X))⁻¹ := by
  obtain ⟨f,hf,hk,h,m,e⟩ := optimal_kind hx hy hn
  have w : ∃ g, basic X g ∧ 0 < g X ∧ f Y = g Y / g X := by
    rcases hk with a|a
    · exact RowMaximum.peak_test hx hf a hy h
    obtain ⟨g,hg,hp,law⟩ := RowTransform.regular_forms hx hf a
    exact ⟨g,hg,hp,law Y hy⟩
  obtain ⟨g,hg,hp,r⟩ := w
  rw [r] at m e h
  exact ⟨g,hg,hp,h,⟨⟨hy,g,hg,hp,rfl⟩,fun _ ha => m.2 (readings_sub hx ha)⟩,m,e⟩

theorem equal_rate (hx : shared X) (Y : Table T) :
    testRate X Y = rowRate X Y := by
  by_cases hy : Y ∈ domain X
  · by_cases hn : constant Y
    · rw [equal_output hx hy hn,row_constant hx hy hn]
    obtain ⟨g,_,_,_,m,_,e⟩ := attain_reading hx hy hn
    have r : sSup (ENNReal.ofReal '' readings X Y) = ENNReal.ofReal (g Y / g X) := by
      refine le_antisymm (sSup_le ?_) (le_sSup (Set.mem_image_of_mem ENNReal.ofReal m.1))
      rintro _ ⟨a,ha,rfl⟩
      exact ENNReal.ofReal_le_ofReal (m.2 ha)
    rw [e,rowRate,ite_eq_left hy,r]
  simp [testRate,rowRate,hy]

theorem strict (hx : shared X) (Y : Table T) : StrictComparison X Y := by
  intro hy n m hn hm h
  by_cases e : constant Y
  · refine ⟨1,by decide,(point_blocks _ _ _ _).mpr ?_⟩
    have a := constant_zero hy.2 e
    have b := nsmul_le_nsmul_right a (1*m)
    rw [smul_zero] at b
    exact b.trans (base _)
  obtain ⟨g,hg,hp,r,b,_,_⟩ := attain_reading hx hy e
  have l := h g hg hp
  refine (comparison_iff hx).mpr (equal_rate hx Y) hy n m hn hm _ r.le ?_ ?_
  · rwa [← mul_div_assoc,div_lt_iff₀ hp]
  exact fun u hu up => b.2 ⟨hy,u,hu,up,rfl⟩

theorem ordinary (X Y : Table T) :
    asymptoticRateOf (stochastic X.row Y.row) = rowFormula X Y :=
  exact_of_strict X Y (fun j => strict (shared_restrict X j) _)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem classical (x : T → A → ℝ) (y : T → B → ℝ) (hx : ∀ i a, 0 ≤ x i a)
    (sx : ∀ i, ∑ a, x i a = 1) (hy : ∀ i b, 0 ≤ y i b) (sy : ∀ i, ∑ b, y i b = 1) :
    asymptoticRateOf (stochastic x y) =
      rowFormula (finiteTable x hx sx) (finiteTable y hy sy) :=
  ordinary (finiteTable x hx sx) (finiteTable y hy sy)

theorem diagonal (x : T → A → ℝ) (y : T → B → ℝ) (hx : ∀ i a, 0 ≤ x i a)
    (sx : ∀ i, ∑ a, x i a = 1) (hy : ∀ i b, 0 ≤ y i b) (sy : ∀ i, ∑ b, y i b = 1) :
    asymptoticRateOf (plainBlocks (fun i => diagLaw (x i)) (fun i => diagLaw (y i))) =
      rowFormula (finiteTable x hx sx) (finiteTable y hy sy) := by
  rw [stochastic_eq]
  exact classical x y hx sx hy sy

end RowLimit

#print axioms RowLimit.attain_reading
#print axioms RowLimit.equal_rate
#print axioms RowLimit.strict
#print axioms RowLimit.ordinary
#print axioms RowLimit.classical
#print axioms RowLimit.diagonal