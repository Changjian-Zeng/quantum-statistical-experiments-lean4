import QuantumCommon.OrderSourceUnitBase

/-! Failure of the endpoint order excludes a whole neighborhood of the
rate. Therefore all smaller rates suffice already to force attainment. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {y r : ℝ} {F : ℕ → ℕ → Prop}

omit [Fintype I] [DecidableEq I] in
theorem unit_slope_obstruction (hy : y ∈ Set.Ioc (0:ℝ) 1) (ha : A.PosSemidef)
    (hr : 0 < r)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → (F i j ↔
      (B - (exp (log y / ((j:ℝ)/i)):ℂ) • A).PosSemidef))
    (hbad : ¬ (B - (exp (log y / r):ℂ) • A).PosSemidef) :
    ∃ b : ℝ, 0 < b ∧ b < r ∧ b ∈ upperBounds (blockSlopes F) := by
  let g (a : ℝ) := (exp (log y / a):ℂ) • A
  have hc : ContinuousAt g r := by
    unfold g
    fun_prop (disch := exact hr.ne')
  have hnot : g r ∉ Set.Iic B := fun h => hbad (Matrix.le_iff.mp h)
  have hnear : g ⁻¹' (Set.Iic B)ᶜ ∈ 𝓝 r := hc (isClosed_Iic.isOpen_compl.mem_nhds hnot)
  obtain ⟨a,c,hR,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨b,hb,hbr⟩ := exists_between (max_lt hR.1 hr)
  have hbp := (max_lt_iff.mp hb).2
  have hbn : g b ∉ Set.Iic B := hs ⟨(max_lt_iff.mp hb).1,hbr.trans hR.2⟩
  refine ⟨b,hbp,hbr,?_⟩
  rintro _ ⟨i,j,hi,hF,rfl⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · simpa [hj] using hbp.le
  by_contra! h
  exact hbn (Matrix.le_iff.mpr (unit_order_down hy ha hbp h.le ((hf i j hi hj).mp hF)))

omit [Fintype I] [DecidableEq I] in
theorem unit_all_floor (hy : y ∈ Set.Ioc (0:ℝ) 1) (ha : A.PosSemidef)
    (h0 : ∀ i : ℕ, F i 0)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → (F i j ↔
      (B - (exp (log y / ((j:ℝ)/i)):ℂ) • A).PosSemidef))
    (h : (B - (exp (log y / r):ℂ) • A).PosSemidef)
    {a : ℝ} (ha' : 0 ≤ a) (har : a ≤ r) (i : ℕ) : F i ⌊a*i⌋₊ := by
  rcases Nat.eq_zero_or_pos i with hi|hi
  · simpa [hi] using h0 0
  rcases Nat.eq_zero_or_pos ⌊a*i⌋₊ with hj|hj
  · rw [hj]
    exact h0 i
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  apply (hf i _ hi hj).mpr
  apply unit_order_down hy ha (div_pos (by exact_mod_cast hj) hi') _ h
  rw [div_le_iff₀ hi']
  exact (Nat.floor_le (mul_nonneg ha' hi'.le)).trans (mul_le_mul_of_nonneg_right har hi'.le)

omit [Fintype I] [DecidableEq I] in
theorem unit_slope_rates (hy : y ∈ Set.Ioc (0:ℝ) 1) (ha : A.PosSemidef)
    (hr : 0 < r) (h0 : ∀ i : ℕ, F i 0)
    (hf : ∀ i j : ℕ, 0 < i → 0 < j → (F i j ↔
      (B - (exp (log y / ((j:ℝ)/i)):ℂ) • A).PosSemidef)) :
    let test := (B - (exp (log y / r):ℂ) • A).PosSemidef
    (EventuallyFloor F r ↔ test) ∧
      ((∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor F a) ↔ test) := by
  intro test
  have forward (h : test) (a : ℝ) (ha' : 0 ≤ a) (har : a ≤ r) : EventuallyFloor F a :=
    ⟨0,fun i _ => unit_all_floor hy ha h0 hf h ha' har i⟩
  refine ⟨⟨?_,fun h => forward h r hr.le le_rfl⟩,
    ⟨?_,fun h a ha' har => forward h a ha' har.le⟩⟩
  · intro hh
    by_contra hbad
    obtain ⟨_,_,hbr,hu⟩ := unit_slope_obstruction hy ha hr hf hbad
    exact hbr.not_ge (eventual_le_block_bound hu hh)
  · intro hh
    by_contra hbad
    obtain ⟨_,hb,hbr,hu⟩ := unit_slope_obstruction hy ha hr hf hbad
    obtain ⟨a,hba,har⟩ := exists_between hbr
    exact hba.not_ge (eventual_le_block_bound hu (hh a (hb.le.trans hba.le) har))

end QuantumCommon
