import OuterComparison.OuterGeometry

/-! A single positive matrix replaces all binary tests for each pair of states. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J] {A B : Sq J}

theorem outer_slack_iff (ha : IsQuantumState A) (hb : IsQuantumState B) (r : ℝ) :
    traceDist A B ha.1.1 hb.1.1 ≤ r ↔
      ∃ U : Sq J, U.PosSemidef ∧ (U - (A - B)).PosSemidef ∧ U.trace.re ≤ r := by
  constructor
  · intro h
    obtain ⟨U,V,hu,hv,e,t,_⟩ := dist_exact ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
    exact ⟨U,hu,by rwa [e,sub_sub_cancel],t.trans_le h⟩
  · rintro ⟨U,hu,hv,h⟩
    apply (outer_test_iff ha hb).mpr
    intro E he
    have v := (frame_trace_test hv he).1
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at v
    exact (sub_nonneg.mp v).trans ((frame_trace_test hu he).2.trans h)

theorem outer_slack_lt_iff (ha : IsQuantumState A) (hb : IsQuantumState B) (r : ℝ) :
    traceDist A B ha.1.1 hb.1.1 < r ↔
      ∃ U : Sq J, U.PosSemidef ∧ (U - (A - B)).PosSemidef ∧ U.trace.re < r := by
  constructor
  · intro h
    obtain ⟨U,hu,hv,t⟩ := (outer_slack_iff ha hb _).mp le_rfl
    exact ⟨U,hu,hv,t.trans_lt h⟩
  · rintro ⟨U,hu,hv,h⟩
    exact ((outer_slack_iff ha hb _).mpr ⟨U,hu,hv,le_rfl⟩).trans_lt h

end QuantumCommon
