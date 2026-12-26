import QuantumCommon.OrderSourceUnitGapBase

/-! A rate-one profile comparison can overstate the attainable rate
by an arbitrarily large factor on commuting binary experiments. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
variable {p c r : ℝ}

theorem unit_gap_exact (hp : p ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hr : 0 < r) :
    let X := crossPair 1 (c^p)
    let Y := binaryRows (bernState p) (bernState (p*c))
    (EventuallyFloor (plainBlocks X Y) r ↔ r ≤ p) ∧
    (EventuallyFloor (overlapBlocks X Y) r ↔ r ≤ p) ∧
    ((∀ a : ℝ, 0 ≤ a → a < r → EventuallyFloor (overlapBlocks X Y) a) ↔ r ≤ p) := by
  have hpc : p*c ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(mul_pos hp.1 hc.1).le,(mul_le_of_le_one_right hp.1.le hc.2.le).trans hp.2.le⟩
  obtain ⟨f,g,_,k⟩ := unit_left_rates (unit_gap_y hp hc)
    (bern_state ⟨hp.1.le,hp.2.le⟩) (bern_state hpc) hr
  have e : exp (log (c^p)/r) ≤ c ↔ r ≤ p := by
    rw [← log_le_log_iff (exp_pos _) hc.1,log_exp,log_rpow hc.1,div_le_iff₀ hr,
      mul_comm (log c) r,← le_div_iff_of_neg (log_neg hc.1 hc.2),
      mul_div_cancel_right₀ _ (log_neg hc.1 hc.2).ne]
  have h := (unit_gap_order hp hc _).trans e
  exact ⟨f.trans h,g.trans h,k.trans h⟩

theorem unit_gap_family (hp : p ∈ Set.Ioo (0:ℝ) 1) (hc : c ∈ Set.Ioo (0:ℝ) 1) :
    let X := crossPair 1 (c^p)
    let Y := binaryRows (bernState p) (bernState (p*c))
    (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile (X 0) (X 1) s ≤ commonProfile (Y 0) (Y 1) s) ∧
    EventuallyFloor (plainBlocks X Y) p ∧
    (∀ r : ℝ, p < r → ¬ EventuallyFloor (overlapBlocks X Y) r) ∧
    ¬ (∀ a : ℝ, 0 ≤ a → a < 1 → EventuallyFloor (overlapBlocks X Y) a) := by
  have hy := unit_gap_y hp hc
  refine ⟨?_,(unit_gap_exact hp hc hp.1).1.mpr le_rfl,?_,
    mt (unit_gap_exact hp hc zero_lt_one).2.2.mp hp.2.not_ge⟩
  · intro s hs
    have e := cross_profile (Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
      (show c^p ∈ Set.Icc (0:ℝ) 1 from ⟨hy.1.le,hy.2⟩) hs
    exact e.trans_le (unit_gap_profile hp hc s hs)
  · exact fun r hr => mt (unit_gap_exact hp hc (hp.1.trans hr)).2.1.mp hr.not_ge

end QuantumCommon
