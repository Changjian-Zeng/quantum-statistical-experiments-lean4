import QuantumDivergenceIdentification.ReadingFlags
import QuantumDivergenceIdentification.Operational

/-! Operational comparison on a spectrum of normalized row evaluations. -/
noncomputable section
namespace QuantumDivergenceIdentification

open DivergenceBarycenter NestOrder NestTensor Set PinnedRates
open scoped ENNReal

variable (u : Rows) {P : Set (Rows → ℝ)}
  (a : Tests (sectorSystem u) (observed u P)) (y : Sector u)

include a in
theorem reading_test {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r ≤ tableQuantumValue u.state y.val.state ↔
      ∀ k : spectrum (sectorSystem u) (observed u P), r * k.val y ≤ 1 := by
  let S := sectorSystem u
  have eq : rate S (S.prod S.unit S.ref) y = tableQuantumValue u.state y.val.state := by
    rw [sector_rate]
    change NestOrder.span R (0 + place u) (place y.val) = _
    rw [zero_add]
    exact (table_rates u.state y.val.state).1
  rw [← eq]
  constructor
  · intro h k
    obtain ⟨d, norm⟩ := a.laws k
    by_cases pos : 0 < k.val y
    · have e := h.trans (d.bound _ _ pos)
      rw [d.prod, d.unit, zero_add, norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
        le_div_iff₀ pos] at e
      exact e
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt pos)).trans zero_le_one
  · intro h
    rw [a.formula]
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hy => ENNReal.ofReal_le_ofReal ?_
    have ad := a.add f hf
    rw [ad.prod, ad.unit, zero_add, le_div_iff₀ hy]
    have t := h ⟨normalize S f, subset_closure (mem_image_of_mem (normalize S) hf)⟩
    change r * (f y / f S.ref) ≤ 1 at t
    rw [← mul_div_assoc, div_le_iff₀ (a.pos _ hf), one_mul] at t
    exact t

include a in
theorem reading_weak_iff :
    1 ≤ tableQuantumValue u.state y.val.state ↔
      ∀ k : spectrum (sectorSystem u) (observed u P), k.val y ≤ 1 := by
  simpa using reading_test u a y one_pos

include a in
theorem reading_comparison :
    ((∀ k : spectrum (sectorSystem u) (observed u P), k.val y < 1) ↔
      1 < tableQuantumValue u.state y.val.state) ∧
    ((∀ k : spectrum (sectorSystem u) (observed u P), k.val y < 1) →
      Large u.val y.val.val ∧ Catalytic u.val y.val.val) ∧
    (Large u.val y.val.val ∨ Catalytic u.val y.val.val →
      ∀ k : spectrum (sectorSystem u) (observed u P), k.val y ≤ 1) := by
  let K := spectrum (sectorSystem u) (observed u P)
  have strict : (∀ k : K, k.val y < 1) ↔ 1 < tableQuantumValue u.state y.val.state := by
    constructor
    · intro h
      have gap : ∃ r : ℝ, 1 < r ∧ ∀ k : K, r * k.val y ≤ 1 := by
        by_cases ne : Nonempty K
        · let _ : CompactSpace K := isCompact_iff_compactSpace.mp a.compact
          obtain ⟨k, _, mx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
            (coord (K := K) y).continuous.continuousOn
          refine ⟨2 - k.val y, by linarith [h k], fun j => ?_⟩
          have le : j.val y ≤ k.val y := mx (mem_univ j)
          nlinarith [h k, sq_nonneg (1 - k.val y)]
        exact ⟨2, by norm_num, fun k => (ne ⟨k⟩).elim⟩
      obtain ⟨r, hr, bound⟩ := gap
      exact (ENNReal.one_lt_ofReal.mpr hr).trans_le
        ((reading_test u a y (zero_lt_one.trans hr)).mpr bound)
    · intro h k
      obtain ⟨r, _, lo, hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
      rw [ENNReal.one_lt_ofReal] at lo
      have bound := (reading_test u a y (zero_lt_one.trans lo)).mp hi.le k
      by_contra! bad
      nlinarith
  exact ⟨strict, fun h => above u.state y.val.state (strict.mp h),
    fun h => (reading_weak_iff u a y).mp (necessary u.state y.val.state h)⟩

end QuantumDivergenceIdentification
