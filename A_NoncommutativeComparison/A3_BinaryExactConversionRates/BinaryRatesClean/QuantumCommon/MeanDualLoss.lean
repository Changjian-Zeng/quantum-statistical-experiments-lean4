import QuantumCommon.MeanDualReverse

/-! Equality on the whole geometric-mean path, with the very same
quantum channel at every parameter, does not imply recovery. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem mean_path_loss {u v : ℝ} (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    let A := meanOutput u v (4/5)
    let B := meanOutput u v (1/5)
    IsFaithfulState criticalA ∧ IsFaithfulState criticalB ∧
    IsFaithfulState A ∧ IsFaithfulState B ∧
    criticalA * criticalB = criticalB * criticalA ∧ A * B ≠ B * A ∧
    Exact (binaryRows criticalA criticalB) (binaryRows A B) ∧
    (∃ T : CPTPMap (Fin 2) (Fin 2), T.apply criticalA = A ∧ T.apply criticalB = B ∧
      ∀ s : ℝ, ∃ M : Sq (Fin 2), HasMean criticalA criticalB s M ∧
        HasMean A B s (T.apply M)) ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile criticalA criticalB s = commonProfile A B s) ∧
    ¬ PositiveExact (binaryRows A B) (binaryRows criticalA criticalB) ∧
    ¬ Exact (binaryRows A B) (binaryRows criticalA criticalB) := by
  intro A B
  have h₀ : (4/5:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h₁ : (1/5:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have ha : ∀ i, 0 ≤ bernLaw (4/5) i := by intro i; fin_cases i <;> norm_num [bernLaw]
  have hb : ∀ i, 0 ≤ bernLaw (1/5) i := by intro i; fin_cases i <;> norm_num [bernLaw]
  obtain ⟨T,hA,hB,hm,hp⟩ := mean_label_paths (mean_frame_unit hv hu)
    (mean_frame_mass e) ha hb
  have hr := mean_output_no_reverse hv hu e
  refine ⟨mean_frame_input h₀,mean_frame_input h₁,mean_frame_output hv hu e h₀,
    mean_frame_output hv hu e h₁,bern_comm _ _,mean_output_noncommuting hv hu,⟨T,?_⟩,
    ⟨T,hA,hB,?_⟩,hp,hr,fun h => hr (exact_positive h)⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
  · intro s
    obtain ⟨M,hM⟩ := hasMean_exists criticalA_state.1 criticalB_state.1 s
    exact ⟨M,hM,hm s M hM⟩

end QuantumCommon
