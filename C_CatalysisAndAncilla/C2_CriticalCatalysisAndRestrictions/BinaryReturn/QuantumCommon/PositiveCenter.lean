import QuantumCommon.Necessary

/-! Strict positivity for a fixed catalyst. Each central block can use a different
channel. The input length and the catalyst used by the assembled channel are shared. -/
namespace QuantumCommon
open CatalystCenterPetz
variable {h a b d : ℕ} {X : Experiment h a} {Y : Experiment h b} {K : Experiment h d}

theorem active_positive_one (hx : IsValidExperiment X) (hy : IsValidExperiment Y)
    (T : Finset (Fin h)) :
    0 < subsetAsymptoticRate T X Y ↔ ∃ n : ℕ, 0 < n ∧ activeBlocks X Y T n 1 := by
  rw [subset_rate_native, positive_iff_one (active_stable X Y T hx hy)]

/-- Assembly preserves the exact input and output lengths. -/
theorem assemble_active (hb : 0 < b) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) {n m : ℕ}
    (hall : ∀ j : Fin D.m, activeBlocks X Y (D.activeSet j) n m) :
    fixedBlocks X Y K n m := by
  apply (center_fixed_iff X Y K n m).mp
  apply catalyticConvertibleWith_of_activeSet_convertible (pow_pos hb m) hk D.toCentralDecomp
  exact fun j _ => (center_subset_iff (D.activeSet j) X Y n m).mpr (hall j)

/-- Uniform one-copy lengths across all central blocks. No equality of channels
across blocks is required. -/
theorem active_joint_length (hx : IsValidExperiment X) (hy : IsValidExperiment Y)
    (D : MinimalCatalystCentralDecomp K) :
    (∀ j : Fin D.m, 0 < subsetAsymptoticRate (D.activeSet j) X Y) ↔
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ j : Fin D.m, activeBlocks X Y (D.activeSet j) n 1 := by
  simp only [active_positive_one hx hy]
  exact joint_length (fun j => active_stable X Y (D.activeSet j) hx hy) 1

/-- The sufficient direction uses only validity. -/
theorem fixed_positive_of_active (hb : 0 < b) (hx : IsValidExperiment X)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K)
    (hall : ∀ j : Fin D.m, 0 < subsetAsymptoticRate (D.activeSet j) X Y) :
    0 < catalyticAsymptoticRate X Y K := by
  obtain ⟨N,hN,h⟩ := (active_joint_length hx hy D).mp hall
  rw [fixed_rate_native, positive_iff_one (fixed_native_stable X Y K hx hy)]
  exact ⟨N,hN,assemble_active hb hk D (h N le_rfl)⟩

theorem fixed_positive_iff_active (hb : 0 < b) (hx : IsFaithfulExperiment X)
    (hi : Function.Injective X) (hy : IsValidExperiment Y) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) :
    0 < catalyticAsymptoticRate X Y K ↔
    ∀ j : Fin D.m, 0 < subsetAsymptoticRate (D.activeSet j) X Y := by
  refine ⟨?_, fixed_positive_of_active hb hx.isValid hy hk D⟩
  intro hr j
  rw [catalyst_center_rate_decomposition hb X hx hi Y hy K hk D] at hr
  exact hr.trans_le (iInf_le _ j)

theorem fixed_positive_joint (hb : 0 < b) (hd : 0 < d) (hx : IsFaithfulExperiment X)
    (hi : Function.Injective X) (hy : IsValidExperiment Y) (hk : IsValidExperiment K) :
    ∃ D : MinimalCatalystCentralDecomp K,
    (0 < catalyticAsymptoticRate X Y K ↔
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ j : Fin D.m, activeBlocks X Y (D.activeSet j) n 1) := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  exact ⟨D, (fixed_positive_iff_active hb hx hi hy hk D).trans (active_joint_length hx.isValid hy D)⟩

theorem active_support_tests (hx : IsValidExperiment X) (hy : IsValidExperiment Y)
    (T : Finset (Fin h)) (hr : 0 < subsetAsymptoticRate T X Y) :
    SupportTests (fun i : ↥T => X i) (fun i : ↥T => Y i) := by
  obtain ⟨n,_,hf⟩ := (active_positive_one hx hy T).mp hr
  exact block_support_tests (fun i : ↥T => ((center_valid_iff X).mp hx i).1) ((plain_one_iff _ _ n).mp hf)

theorem fixed_active_tests (hb : 0 < b) (hx : IsFaithfulExperiment X)
    (hi : Function.Injective X) (hy : IsValidExperiment Y) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (hr : 0 < catalyticAsymptoticRate X Y K)
    (j : Fin D.m) :
    SupportTests (fun i : ↥(D.activeSet j) => X i) (fun i : ↥(D.activeSet j) => Y i) :=
  active_support_tests hx.isValid hy _ ((fixed_positive_iff_active hb hx hi hy hk D).mp hr j)

end QuantumCommon
