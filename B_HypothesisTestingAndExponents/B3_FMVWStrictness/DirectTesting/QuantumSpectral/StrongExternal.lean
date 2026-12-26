import QuantumSpectral.StrongSingular
import QuantumSpectral.StrongNet

namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

private theorem endpoint_domination {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (1-t) • binaryState 0 ≤ binaryState t := by
  have h : binaryState t - (1-t) • binaryState 0 = t • binaryState 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [binaryState, Complex.real_smul]
  rw [Matrix.le_iff, h]
  exact (binary_state (t := 1) ⟨zero_le_one, le_rfl⟩).1.smul ht.1.le

private theorem no_endpoint_return {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (δ : ℝ) :
    ¬ OrderCover {binaryState t} endpointState δ := by
  intro h
  obtain ⟨Y, hY, hy⟩ := h _ (mem_singleton _)
  have eq : Y = binaryState 0 := hY
  rw [eq] at hy
  have h0 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hy).diag_nonneg (i := 1))).1
  simp [binaryState] at h0
  exact (mul_pos (Real.exp_pos (-δ)) ht.1).not_ge h0

/-- A one-sided external cover can change a zero exponent into the largest
possible exponent at every positive threshold, even for singleton families. -/
theorem external_cover_gap {ε : ℝ} (he : 0 < ε) :
    ∃ X : Space 2, StateFamily {X} ∧ OrderCover endpointState {X} ε ∧
      (∀ δ : ℝ, ¬ OrderCover {X} endpointState δ) ∧
      ∀ r : ℝ, strongRate {X} endpointState r = 0 ∧ strongRate {X} {X} r = max 0 r := by
  let t := 1 - Real.exp (-ε)
  have ht : t ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)), sub_le_self _ (Real.exp_pos _).le⟩
  have hs : StateFamily {binaryState t} := punctured_states.single ⟨t,ht,rfl⟩
  refine ⟨binaryState t, hs, ?_, no_endpoint_return ht, fun r =>
    ⟨binary_rate ht r, rate_closure_inter hs hs ?_ r⟩⟩
  · rintro Y (rfl : Y = binaryState 0)
    exact ⟨_, mem_singleton _, by simpa only [t, sub_sub_cancel] using endpoint_domination ht⟩
  · exact ⟨_, subset_closure (mem_singleton _), subset_closure (mem_singleton _)⟩

/-- With an extra covering point the same alternative pair works at all tolerances. -/
theorem fixed_external_cover_gap :
    ∃ S U : Set (Space 2), StateFamily S ∧ StateFamily U ∧ S.Finite ∧ U.Finite ∧
      (∀ ε : ℝ, 0 ≤ ε → OrderCover endpointState U ε) ∧
      ∀ r : ℝ, strongRate S endpointState r = 0 ∧ strongRate S U r = max 0 r := by
  let S : Set (Space 2) := {binaryState 1}
  let U := S ∪ endpointState
  have ht : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hs : StateFamily S := punctured_states.single ⟨1, ht, rfl⟩
  have hu : StateFamily U := by
    refine ⟨hs.1.mono subset_union_left, ?_⟩
    rintro X (hX | hX)
    · exact hs.2 X hX
    · exact endpoint_state.2 X hX
  have hi : (closure S ∩ closure U).Nonempty := by
    obtain ⟨X, hX⟩ := hs.1
    exact ⟨X, subset_closure hX, subset_closure (Or.inl hX)⟩
  refine ⟨S, U, hs, hu, finite_singleton _, (finite_singleton _).union (finite_singleton _),
    ?_, fun r => ⟨binary_rate ht r, rate_closure_inter hs hu hi r⟩⟩
  intro ε he Y hY
  refine ⟨Y, Or.inr hY, ?_⟩
  have h := (endpoint_state.2 Y hY).1.smul
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)))
  rw [sub_smul, one_smul] at h
  exact Matrix.le_iff.mpr h

end QuantumSpectral
