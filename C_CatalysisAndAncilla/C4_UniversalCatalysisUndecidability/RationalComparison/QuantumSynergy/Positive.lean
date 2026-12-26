import QuantumSynergy.TaskStates

/-! The ordinary rate of each fixed task is strictly positive. The
finite input length for preparing one target copy may depend on the task. -/
namespace QuantumSynergy
open CatalystCenterPetz

private theorem prepare_one {h a b : ℕ} (hb : 0 < b)
    (X : Experiment h a) (hx : IsValidExperiment X) (inj : Function.Injective X)
    (Y : Experiment h b) (hy : IsFaithfulExperiment Y) :
    ∃ n : ℕ, 0 < n ∧
      SubsetExactConvertible Finset.univ (expTensorPow X n) (expTensorPow Y 1) := by
  obtain ⟨n,hn,Φ,act⟩ := exists_finite_sample_faithful_prep_cptp hb Finset.univ X
    (fun i _ => hx i) (fun _ _ _ _ ne eq => ne (inj eq)) Y (fun i _ => hy i)
  have unit : IsDensityMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨isPSD_one 1, by simp⟩
  refine ⟨n,hn,(prependStateCPTP 1 unit b).comp Φ,fun i hi => ?_⟩
  change ((prependStateCPTP 1 unit b).comp Φ).apply (matTensorPow (X i) n) =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ Y i
  rw [CPTPMap.comp_apply,act i hi,prependStateCPTP_apply]

theorem positive_ordinary (q : ℕ) {h : ℕ} (hh : 3 ≤ h) :
    0 < unassistedAsymptoticRate (sourceAt q h) (targetAt q h) := by
  obtain ⟨hx,inj,hy⟩ := task_states q hh
  obtain ⟨n,hn,block⟩ := prepare_one (by omega) _ hx.isValid inj _ hy
  rw [unassistedAsymptoticRate_eq_univ]
  refine lt_of_lt_of_le ?_ (single_block_le_subsetAsymptoticRate _
    _ _ (fun i _ => (hx i).2) hn block)
  exact ENNReal.ofReal_pos.mpr (div_pos (by norm_num) (Nat.cast_pos.mpr hn))

end QuantumSynergy
