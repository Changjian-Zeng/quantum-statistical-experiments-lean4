import Mathlib.Topology.Algebra.Ring.Real

/-! Power comparisons are closed under arbitrarily small changes
to the target. The exponents are fixed, and either may vanish. -/
namespace QuantumCommon

theorem outer_power_limit {u v : ℝ} {n m : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : ℝ, |w - v| < ε ∧ u ^ n ≤ w ^ m) :
    u ^ n ≤ v ^ m := by
  have s : IsClosed {w : ℝ | u ^ n ≤ w ^ m} :=
    isClosed_le continuous_const (continuous_id.pow m)
  change v ∈ {w : ℝ | u ^ n ≤ w ^ m}
  rw [← s.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, e⟩ := h ε hε
  exact ⟨w,e,by rw [dist_comm, Real.dist_eq]; exact hw⟩

theorem outer_power_limit_rows {τ : Type} {u v : τ → ℝ} {n m : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : τ → ℝ,
      (∀ i, |w i - v i| < ε) ∧ ∀ i, u i ^ n ≤ w i ^ m) :
    ∀ i, u i ^ n ≤ v i ^ m := by
  intro i
  apply outer_power_limit
  intro ε hε
  obtain ⟨w,hw,e⟩ := h ε hε
  exact ⟨w i,hw i,e i⟩

end QuantumCommon
