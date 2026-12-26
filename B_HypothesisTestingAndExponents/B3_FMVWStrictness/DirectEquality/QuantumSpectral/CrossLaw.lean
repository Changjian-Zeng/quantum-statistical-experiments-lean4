import QuantumSpectral.ProfileFace
import QuantumSpectral.LinearPeakFinite

/-! Equality in the fidelity estimate is a transverse hull question.
At and below the cutoff equality is automatic. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {P J : Space m} {f : ℝ}

theorem profile_cross (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (s : RootSection A P J) (hf : f = topOverlap A T) (hr : Real.exp (-r) < f^2) :
    r - strongRate {A} T r = cappedLog r (f^2) ↔ 0 ∈ hull (crossSet A P T f) := by
  rw [profile_exact ha ht ct hf hr]
  constructor
  · intro h
    apply cross_forward s (exposed_hull ha ht ct hf hr h)
    rintro Y ⟨⟨Z,hz,hy⟩,eq⟩
    have le : rootFidelity A Z ≤ f := hf.symm ▸ (maximal_overlap ha ht ct).2 (mem_image_of_mem _ hz)
    have blocks := rootFidelity_blocks ha hy le eq s.hp.isHermitian.eq s.pr ⟨J,s.jr.symm⟩
    exact ⟨Z,hz,blocks.2⟩
  · intro h
    have pos : 0 < f := by
      have n : 0 ≤ f := hf.symm ▸ (profile_bound ha ht ct).1
      exact lt_of_le_of_ne n (by intro e; nlinarith [Real.exp_pos (-r)])
    have k := cross_reverse s ha.1 (fun Z hz => (ht.2 Z hz).1) pos h
    intro p pp b hb
    apply k p pp b
    rintro Y ⟨Z,hz,hY⟩
    exact hb Y ⟨Z,pool_inclusion T r hz,hY⟩

theorem profile_cases (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (s : RootSection A P J) (hf : f = topOverlap A T) (r : ℝ) :
    r - strongRate {A} T r = cappedLog r (f^2) ↔
      f^2 ≤ Real.exp (-r) ∨ 0 ∈ hull (crossSet A P T f) := by
  rcases le_or_gt (f^2) (Real.exp (-r)) with lo|hi
  · rw [cutoff ha ht ct (hf ▸ lo),cappedLog,max_eq_left lo,Real.log_exp,neg_neg,sub_zero]
    exact iff_of_true rfl (Or.inl lo)
  · rw [or_iff_right hi.not_ge]
    exact profile_cross ha ht ct s hf hi

theorem finite_profile (ha : A ∈ flatStates m) (ht : StateFamily T) (ft : T.Finite)
    (s : RootSection A P J) (hf : f = topOverlap A T) (r : ℝ) :
    r - strongRate {A} T r = cappedLog r (f^2) ↔
      f^2 ≤ Real.exp (-r) ∨ ∃ B ∈ T, B * P = f^2 • A := by
  rw [profile_cases ha ht ft.isCompact s hf r,cross_finite_label s ha.1 ft]

theorem strict_full (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hu : IsUnit A) (hne : A ∉ T) (hr : Real.exp (-r) < topOverlap A T ^2) :
    cappedLog r (topOverlap A T ^2) < r - strongRate {A} T r := by
  obtain ⟨Q,D,s⟩ := rootSection_exists ha.1
  apply lt_of_le_of_ne (cappedLog_fidelity ha ht ct r)
  intro h
  have v := (profile_cross ha ht ct s rfl hr).mp h.symm
  exact hne ((cross_full s ha hu ht (profile_bound ha ht ct).1).mp v).2

end QuantumSpectral
