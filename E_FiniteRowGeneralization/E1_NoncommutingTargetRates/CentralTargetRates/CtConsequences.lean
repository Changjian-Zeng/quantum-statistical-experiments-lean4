import DirectionalCalibration

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

theorem ordinary_le_free (X : T → Sq I) (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (plainBlocks X Y) ≤ freeRate X Y := by
  apply le_iInf
  intro ε
  refine le_iSup_of_le ⟨Y,⟨hy,trivial⟩,fun i => ?_⟩ le_rfl
  simp only [sub_self,halfTrace,CFC.abs_zero,trace_zero,Complex.zero_re,zero_div]
  exact ε.2

theorem eventual_below (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ} (hr : 0 ≤ r) (h : ENNReal.ofReal r < asymptoticRateOf (plainBlocks X Y)) :
    ∀ᶠ n : ℕ in atTop, plainBlocks X Y n ⌊r*n⌋₊ := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  rw [rate_eq_blocks hs,lt_sSup_iff] at h
  obtain ⟨_,⟨_,⟨n,m,hn,g,rfl⟩,rfl⟩,ht⟩ := h
  exact eventually_atTop.mpr (eventual_of_better_block hs hn g hr
    (lt_of_not_ge fun h' => ht.not_ge (ENNReal.ofReal_le_ofReal h')))

theorem strict_equal_cyclic [Fintype T] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (h : 1 < asymptoticRateOf (plainBlocks X Y)) :
    (∀ᶠ n : ℕ in atTop, plainBlocks X Y n n) ∧
    (∀ᶠ n : ℕ in atTop, ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (X i) (n+n)) K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) ∧ PreparedReturn X Y := by
  have he : ∀ᶠ n : ℕ in atTop, plainBlocks X Y n n := by
    simpa using eventual_below hx hy (r := 1) zero_le_one (by simpa using h)
  have hp := (eventually_gt_atTop 0).and he
  obtain ⟨n,hn,hb⟩ := hp.exists
  exact ⟨he,hp.mono (fun _ h' => prepared_return_double hx hy h'.1 h'.2),
    prepared_return_of_equal hx hy hn hb⟩

theorem noisy_blocks [Fintype T] [Nonempty T] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {σ : Sq J} (hσ : IsFaithfulState σ) {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < freeRate X Y) (b : Set.Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, plainBlocks X (mixedRows Y σ b) n ⌊r*n⌋₊ := by
  rw [free_rate_line hx hy hσ] at h
  exact eventual_below hx (mixed_row_states hy hσ.isQuantumState b.2) hr
    (h.trans_le (iInf_le _ b))

end CentralTargetRates
