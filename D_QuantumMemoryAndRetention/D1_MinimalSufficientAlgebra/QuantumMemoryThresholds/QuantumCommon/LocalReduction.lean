import QuantumCommon.Sufficient

/-! Row representatives may be chosen separately on each active set. -/
namespace QuantumCommon
open CatalystCenterPetz
open scoped ENNReal
variable {h a b d : ℕ} {X : Experiment h a} {Y : Experiment h b} {K : Experiment h d}

/-- Removing duplicates does not change any ordinary conversion on the subset. -/
theorem subset_representatives (T : Finset (Fin h))
    (he : ∀ i ∈ T, ∀ j ∈ T, X i = X j → Y i = Y j) :
    ∃ U : Finset (Fin h), U ⊆ T ∧ Set.InjOn X U ∧
      subsetAsymptoticRate U X Y = subsetAsymptoticRate T X Y := by
  classical
  have hs : Set.SurjOn X (T : Set (Fin h)) (T.image X) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i,hi,rfl⟩
  obtain ⟨U,hsub,hinj,him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hu : U ⊆ T := fun _ hi => hsub hi
  refine ⟨U,hu,hinj,le_antisymm ?_ (subsetAsymptoticRate_antitone hu X Y)⟩
  apply asymptoticRateOf_mono
  rintro n m ⟨Φ,hΦ⟩
  refine ⟨Φ,fun i hi => ?_⟩
  have hmem : X i ∈ U.image X := him.symm ▸ Finset.mem_image_of_mem X hi
  obtain ⟨j,hj,hx⟩ := Finset.mem_image.mp hmem
  have hy := he j (hu hj) i hi hx
  simpa only [expTensorPow,hx,hy] using hΦ j hj

theorem one_copy_injective {A B : Matrix (Fin b) (Fin b) ℂ}
    (e : matTensorPow A 1 = matTensorPow B 1) : A = B := by
  have ee := congrArg (fun M => Matrix.submatrix M (wordIndex b 1) (wordIndex b 1)) e
  simp only [center_power_zero,zero_power_word] at ee
  ext i j
  simpa [BlockDiagMemory.tensorPowerMat_apply] using
    congrArg (fun M => M (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) ee

/-- Local channel supplied by a fixed-catalyst block on a nonempty active set.
Every row returns a faithful local auxiliary state exactly. -/
theorem local_active_channel (hx : IsFaithfulExperiment X) (hy : IsValidExperiment Y)
    (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K)
    (j : Fin D.m) (hne : (D.activeSet j).Nonempty)
    {n m : ℕ} (hf : fixedBlocks X Y K n m) :
    ∃ (r : ℕ) (_ : 0 < r) (π : Experiment h r) (_ : IsFaithfulExperiment π)
      (Φ : CPTPMap (a ^ n * r) (b ^ m * r)),
      ∀ i ∈ D.activeSet j, Φ.apply (CatalystCenterPetz.matTensor (matTensorPow (X i) n) (π i)) =
        CatalystCenterPetz.matTensor (matTensorPow (Y i) m) (π i) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨Ψ,hΨ⟩ := (center_fixed_iff X Y K n m).mpr hf
  obtain ⟨L,_,Q,hQ,_,hSum,hCom,hLoc⟩ :=
    general_catalytic_channel_block_decomposition (Nat.zero_le _ |>.trans_lt i.isLt)
      _ (isFaithfulExperiment_expTensorPow hx n) _ (isValidExperiment_expTensorPow hy m)
      K hk Ψ hΨ
  obtain ⟨u,_,hsub⟩ :=
    exists_channel_block_covering_minimal_central hk D Q hQ hSum hCom j
  obtain ⟨r,hr,π,hπ,Φ,hΦ⟩ := hLoc u ⟨i,(Finset.mem_filter.mp (hsub hi)).2⟩
  exact ⟨r,hr,π,hπ,Φ,fun k h => hΦ k (Finset.mem_filter.mp (hsub h)).2⟩

set_option maxHeartbeats 1200000 in
/-- An ordinary upper bound for every block, given local equality preservation. -/
theorem fixed_slope_under_local_equality (hb : 0 < b) (hx : IsFaithfulExperiment X)
    (hy : IsValidExperiment Y) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (j : Fin D.m)
    (he : ∀ i ∈ D.activeSet j, ∀ k ∈ D.activeSet j, X i = X k → Y i = Y k)
    {n m : ℕ} (hn : 0 < n) (hf : fixedBlocks X Y K n m) :
    ENNReal.ofReal ((m : ℝ) / n) ≤ subsetAsymptoticRate (D.activeSet j) X Y := by
  by_cases hne : (D.activeSet j).Nonempty
  · obtain ⟨r,hr,π,hπ,Φ,hΦ⟩ := local_active_channel hx hy hk D j hne hf
    obtain ⟨U,hu,hinj,heq⟩ := subset_representatives _ he
    rw [← heq]
    exact faithful_catalytic_block_rate_le_subsetAsymptoticRate hb hr U X Y
      (fun i _ => (hx i).isDensityMatrix)
      (fun _ hi _ hk hne e => hne (hinj hi hk e)) π
      (fun i _ => hπ i) hn Φ (fun i hi => hΦ i (hu hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,subsetAsymptoticRate_empty hb]
    exact le_top

end QuantumCommon
