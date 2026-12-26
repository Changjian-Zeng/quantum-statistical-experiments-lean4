import FlagComparison

noncomputable section
namespace ConsumerFc
open QuantumCommon Matrix QCert BlockDiagMemory Real Filter Topology
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

abbrev marked (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :=
  fcRows X (fcMass ∅ (fcLimit X Y ∅))

theorem valid (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : SharedRange (Y 0) (Y 1)) : ∀ i, IsQuantumState (marked X Y i) :=
  fcRows_state hx (fun i => (fcMass_pos ∅ _ i).le)
    (fcMass_le ∅ (fcLimit_spec hx hy (fcAt_empty_of_shared hx hy hs)).2.1)

theorem necessity (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1)) {n m : ℕ}
    (h : plainBlocks (marked X Y) Y n m) :
    commonRoot (Y 0) (Y 1) ^ n ≤ maximalMass (Y 0) (Y 1) m := by
  have ht := (fcLimit_spec hx hy (fcAt_empty_of_shared hx hy hs)).2.1
  have hE : fcBlock X n 0 = fcBlock X n 1 := by unfold fcBlock; rw [he]
  have hp := (psd_root_positive (hy 0).1 (hy 1).1).mpr hs
  have hg := (fcRows_power_iff (J := ∅) hx (fcBlock_state hy m) ht n).mp h
  rw [fcAt_empty_iff_of_equal (fcBlock_state hx n) (fcBlock_state hy m) hE,
    fcBlock_traces,fcLimit_equal_input hx hy he hs,mul_neg,neg_neg,exp_nat_mul,exp_log hp] at hg
  exact le_csSup ⟨_,subtrace_le⟩ hg

theorem noConstant (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1)) {s : ℝ}
    (hi : s ∈ Set.Ioo (0:ℝ) 1) (hm : commonProfile (Y 0) (Y 1) s = commonRoot (Y 0) (Y 1))
    (hg : commonRoot (Y 0) (Y 1) ∉ commonTraces (Y 0) (Y 1)) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ¬ plainBlocks (marked X Y) Y (n+K) n := by
  have hp := (psd_root_positive (hy 0).1 (hy 1).1).mpr hs
  have h := interior_dichotomy (hy 0).1 (hy 1).1 hi (hm.symm ▸ hp)
  rw [hm] at h
  rcases h with h|h
  · exact (hg ((mass_saturation (hy 0).1 (hy 1).1 Nat.one_pos).mp (h 1).ge)).elim
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hp K))] with n hn
  intro hu
  have hh := necessity hx hy he hs hu
  rw [pow_add,mul_comm] at hh
  exact hn.not_ge ((le_div_iff₀ (pow_pos hp n)).mpr hh)

theorem supply (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : IsLUB (blockSlopes (plainBlocks X Y)) 1) :
    ∃ l : ℕ, plainBlocks X Y (1+l) 1 := by
  have h := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  obtain ⟨N,hN⟩ := ((block_limit_iff h).mp hu).2.1 (1/2) (by norm_num) (by norm_num)
  exact ⟨N+1,h.down (hN (1+(N+1)) (by omega))
    (Nat.le_floor (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]))⟩

theorem negligible (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : IsLUB (blockSlopes (plainBlocks X Y)) 1) :
    Tendsto (fun n : ℕ => (fcExtra X Y 1 1 n : ℝ) / n) atTop (𝓝 0) := by
  have h := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have he := supply hx hy hu
  have hg : fcExtraLimit X Y 1 1 = 0 := by
    apply (fcExtra_rate_iff hx hy he Nat.one_pos).mpr
    simpa using ((block_limit_iff h).mp hu).2.1
  rw [← hg]
  exact (fcExtra_spec hx hy he).1

theorem divergence (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : IsLUB (blockSlopes (plainBlocks X Y)) 1)
    (hn : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ¬ plainBlocks X Y (n+K) n) :
    Tendsto (fcExtra X Y 1 1) atTop atTop := by
  have h := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  apply tendsto_atTop.2
  intro K
  filter_upwards [hn K] with n hg
  by_contra! he
  have ht : plainBlocks X Y (n*1+fcExtra X Y 1 1 n) (n*1) :=
    (fcExtra_min hx hy (supply hx hy hu) n).1
  simp only [Nat.mul_one] at ht
  exact hg (pad_input h ht (Nat.add_le_add_left he.le _))


theorem criticalSlope (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : SharedRange (Y 0) (Y 1)) (hp : 0 < fcLimit X Y ∅) :
    IsLUB (blockSlopes (plainBlocks (marked X Y) Y)) 1 :=
  (fcCritical_rate hx hy (fcAt_empty_of_shared hx hy hs) hp).1

theorem marked_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1)) (n m : ℕ) :
    plainBlocks (marked X Y) Y n m ↔
      -log (maximalMass (Y 0) (Y 1) m) ≤ (n:ℝ) * fcLimit X Y ∅ := by
  have ht := (fcLimit_spec hx hy (fcAt_empty_of_shared hx hy hs)).2.1
  have hg : IsGreatest (commonTraces (fcBlock Y m 0) (fcBlock Y m 1))
      (maximalMass (Y 0) (Y 1) m) := by
    rw [fcBlock_traces]
    exact common_trace_max (tpow_psd (hy 0).1 m) (tpow_psd (hy 1).1 m)
  have hf := fcAt_empty_from_common (fcBlock_state hx n) (fcBlock_state hy m)
    (fcBlock_mass_pos hy hs m) hg.1
  exact (fcRows_power_iff hx (fcBlock_state hy m) ht n).trans
    ((fcCost_iff (fcBlock_state hx n) ⟨_,hf⟩ _).trans
      (by rw [fcCost_equal_input hx hy he hs]))

theorem minimum (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1))
    (hp : 0 < fcLimit X Y ∅) (n : ℕ) :
    fcExtra (marked X Y) Y 1 1 n =
    ⌈(-log (maximalMass (Y 0) (Y 1) n) - n * fcLimit X Y ∅) / fcLimit X Y ∅⌉₊ := by
  have hz := valid hx hy hs
  have h := fcExtra_min hz hy (supply hz hy (criticalSlope hx hy hs hp)) n
  have hiff (k : ℕ) : plainBlocks (marked X Y) Y (n*1+k) (n*1) ↔
      ⌈(-log (maximalMass (Y 0) (Y 1) n) - n * fcLimit X Y ∅) / fcLimit X Y ∅⌉₊ ≤ k := by
    rw [Nat.mul_one,marked_iff hx hy he hs,Nat.ceil_le,div_le_iff₀ hp,sub_le_iff_le_add,
      Nat.cast_add,add_mul,add_comm ((n:ℝ)*_)]
  exact le_antisymm (h.2 ((hiff _).mpr le_rfl)) ((hiff _).mp h.1)

theorem split (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1)) {s : ℝ}
    (hi : s ∈ Set.Ioo (0:ℝ) 1) (hm : commonProfile (Y 0) (Y 1) s = commonRoot (Y 0) (Y 1))
    (hp : 0 < fcLimit X Y ∅) :
    (∀ n : ℕ, plainBlocks (marked X Y) Y n n) ∨
    (Tendsto (fcExtra (marked X Y) Y 1 1) atTop atTop ∧
      Tendsto (fun n : ℕ => (fcExtra (marked X Y) Y 1 1 n : ℝ) / n) atTop (𝓝 0)) := by
  have hz := valid hx hy hs
  have h := criticalSlope hx hy hs hp
  by_cases ha : commonRoot (Y 0) (Y 1) ∈ commonTraces (Y 0) (Y 1)
  · left
    rintro (_|n)
    · exact (plain_stable _ _ (fun i => (hz i).2) (fun i => (hy i).2)).empty 0
    exact (fcLimit_equal_input_critical hx hy he hs (Nat.succ_pos n)).mpr ha
  · exact Or.inr ⟨divergence hz hy h (noConstant hx hy he hs hi hm ha),negligible hz hy h⟩

theorem coinTail (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ¬ plainBlocks fcCoinInput fcCoinOutput (n+K) n := by
  rw [fcCoinInput_eq]
  exact noConstant fcSameInput_state fcCoinOutput_state rfl fcCoinOutput_shared
    (s := 1/2) (by constructor <;> norm_num) (critical_half.trans critical_root.symm)
    critical_root_missing K

theorem coinGrowth :
    Tendsto (fcExtra fcCoinInput fcCoinOutput 1 1) atTop atTop ∧
    Tendsto (fun n : ℕ => (fcExtra fcCoinInput fcCoinOutput 1 1 n : ℝ) / n) atTop (𝓝 0) :=
  ⟨divergence fcCoinInput_state fcCoinOutput_state fcCoinInput_rate.1 coinTail,
    negligible fcCoinInput_state fcCoinOutput_state fcCoinInput_rate.1⟩


theorem boundedSubsequence (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1)) {s : ℝ}
    (hi : s ∈ Set.Ioo (0:ℝ) 1) (hm : commonProfile (Y 0) (Y 1) s = commonRoot (Y 0) (Y 1)) :
    (∃ K : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ plainBlocks (marked X Y) Y (n+K) n) ↔
    ∀ n : ℕ, plainBlocks (marked X Y) Y n n := by
  constructor
  · rintro ⟨K,h⟩
    have ha : commonRoot (Y 0) (Y 1) ∈ commonTraces (Y 0) (Y 1) := by
      by_contra hh
      obtain ⟨N,hN⟩ := eventually_atTop.1 (noConstant hx hy he hs hi hm hh K)
      obtain ⟨n,hn,hg⟩ := h N
      exact hN n hn hg
    rintro (_|n)
    · exact (plain_stable _ _ (fun i => (valid hx hy hs i).2) (fun i => (hy i).2)).empty 0
    exact (fcLimit_equal_input_critical hx hy he hs (Nat.succ_pos n)).mpr ha
  · exact fun h => ⟨0,fun N => ⟨N,le_rfl,h N⟩⟩

theorem deficit_nonneg (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1)) {n : ℕ} (hn : 0 < n) :
    0 ≤ -log (maximalMass (Y 0) (Y 1) n) - n * fcLimit X Y ∅ := by
  have hb := (fcLimit_spec hx hy (fcAt_empty_of_shared hx hy hs)).2.2 n hn
  unfold fcBlockCost at hb
  rw [fcCost_equal_input hx hy he hs,le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm] at hb
  exact sub_nonneg.mpr hb

theorem transfer (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (he : X 0 = X 1) (hs : SharedRange (Y 0) (Y 1))
    (hp : 0 < fcLimit X Y ∅) {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) {c : ℝ}
    (hl : Tendsto (fun n : ℕ =>
      (-log (maximalMass (Y 0) (Y 1) n) - n * fcLimit X Y ∅) / g n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (fcExtra (marked X Y) Y 1 1 n : ℝ) / g n)
      atTop (𝓝 (c / fcLimit X Y ∅)) := by
  have hu := hl.div_const (fcLimit X Y ∅)
  have hv : Tendsto (fun n => (1:ℝ) / g n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  have ht := hu.add hv
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu ht
  · filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
    simp only [minimum hx hy he hs hp]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hn.le
  · filter_upwards [hg.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hn'
    simp only [minimum hx hy he hs hp]
    rw [div_right_comm _ (g n),← add_div]
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg (deficit_nonneg hx hy he hs hn') hp.le)).le hn.le

theorem coinMinimum (n : ℕ) :
    fcExtra fcCoinInput fcCoinOutput 1 1 n =
    ⌈(-log (maximalMass criticalA criticalB n) - n * (-log (4/5))) / (-log (4/5))⌉₊ := by
  rw [fcCoinInput_eq]
  have h := minimum fcSameInput_state fcCoinOutput_state rfl fcCoinOutput_shared
    fcCoin_limit_pos n
  rw [fcCoin_limit] at h
  exact h


theorem coinOutputLoss (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ¬ plainBlocks fcCoinInput fcCoinOutput n (n-K) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (coinTail K)
  filter_upwards [eventually_ge_atTop (N+K)] with n hn
  have hh := h (n-K) (by omega)
  rwa [Nat.sub_add_cancel (by omega : K ≤ n)] at hh

theorem coinWindowFailure {a : ℕ} (ha : 0 < a) :
    ¬ FcWindow (plainBlocks fcCoinInput fcCoinOutput) 1 1 a := by
  intro hw
  have h := (fcPhysical_window fcCoinInput_state fcCoinOutput_state 1 Nat.one_pos).mpr
    ⟨a,ha,hw⟩
  have hh : (1:ℝ) ∈ eventualRates (plainBlocks fcCoinInput fcCoinOutput) :=
    ⟨zero_le_one,by simpa using h⟩
  rw [fcCoinInput_eventual] at hh
  exact (lt_irrefl _) hh.2

theorem extraAdjacent (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : IsLUB (blockSlopes (plainBlocks X Y)) 1) :
    EventuallyFloor (plainBlocks X Y) 1 ↔
      ∃ a : ℕ, 0 < a ∧ fcExtra X Y 1 1 a = 0 ∧ fcExtra X Y 1 1 (a+1) = 0 := by
  have hz (k : ℕ) : plainBlocks X Y k k ↔ fcExtra X Y 1 1 k = 0 := by
    have h := fcExtra_min hx hy (supply hx hy hu) k
    constructor
    · intro hg
      exact Nat.eq_zero_of_le_zero (h.2 (by simpa using hg))
    · intro he
      have hg : plainBlocks X Y (k*1+fcExtra X Y 1 1 k) (k*1) := h.1
      simpa only [he,Nat.add_zero,Nat.mul_one] using hg
  simp only [fcAdjacent_iff hx hy,hz]


/-- A finite grid on the actual compressed pair supplies an ordinary
    block conversion. The rank belongs to the matrix tested on the grid. -/
theorem compressed {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D} {l d a b : ℕ} {z t K : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l) (hd : 2 ≤ d)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i))
    (pre : Exact (fcBlock X (a*l)) R) (post : Exact S (fcBlock Y (b*l)))
    (u : WinFace R) (v : WinFace S)
    (hK : -log (altMinimum u) - log (altMinimum v) ≤ l*K)
    {C : Sq (u.W × v.W)} (hc : WinSDP u v (exp t) (fcFaceBlockNet K l d) C)
    (hm : log 16 + max 0 (t+l*K/d) + log C.rank + (-log (binFailure X)) ≤
      l * ((-log (binFailure X)) * (b/z-a))) :
    EventuallyFloor (plainBlocks X Y) z := by
  obtain ⟨_,_,_,_,_,_,h⟩ := fcFace_geo_block hr hs u v hd hK
  have hg := h t C hc
  have hu := altLevel_mono (exp_pos _) (exp_le_exp.mpr (le_max_right (0:ℝ) _)) hg
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hu.1
  have hh := (altLevel_channel (hr 0).1 (hs 0).1 u v
    (one_le_exp_iff.mpr (le_max_left 0 (t+l*K/d))) Ψ).mp hu
  refine winVia_rate (b := b) hx hy hX ha hz hl hr hs pre post u v Ψ hh ?_
  rwa [log_exp]

/-- Here the grid is tested before adding the source flag. The same C
    serves the shifted comparison and the actual delivery bound. -/
theorem compressedShift {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    {R : Fin 2 → Sq H} {S : Fin 2 → Sq D} {l d a b : ℕ} {z t K s : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hX : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ha : 0 < a) (hz : 0 < z) (hl : 0 < l) (hd : 2 ≤ d)
    (hr : ∀ i, IsQuantumState (R i)) (hs : ∀ i, IsQuantumState (S i)) (hp : 0 ≤ s)
    (pre : Exact (fcBlock X (a*l)) (fcRows R ![exp (-s),1]))
    (post : Exact S (fcBlock Y (b*l))) (u : WinFace R) (v : WinFace S)
    (hK : -log (altMinimum (fcFace u (exp_pos (-s)) (exp_le_one_iff.mpr (neg_nonpos.mpr hp)))) -
      log (altMinimum v) ≤ l*K)
    {C : Sq (u.W × v.W)} (hc : WinSDP u v (exp t) (fcFaceBlockNet K l d) C)
    (hm : log 16 + max 0 (t-s+l*K/d) + log C.rank + (-log (binFailure X)) ≤
      l * ((-log (binFailure X)) * (b/z-a))) :
    EventuallyFloor (plainBlocks X Y) z := by
  have h₁ : ∀ i, 0 ≤ (![exp (-s),1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact (exp_pos _).le
    · exact zero_le_one
  have h₂ : ∀ i, (![exp (-s),1] : Fin 2 → ℝ) i ≤ 1 := by
    intro i
    fin_cases i
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    · exact le_rfl
  have hh := (fcShift_exact (hr 0).1 u v hp (t-s) (fcFaceBlockNet K l d) C).mpr
    (by rwa [show s+(t-s)=t by ring])
  exact compressed hx hy hX ha hz hl hd (fcRows_state hr h₁ h₂) hs pre post
    (fcFace u (exp_pos (-s)) (h₂ 0)) v hK hh hm

end ConsumerFc

#print axioms ConsumerFc.marked
#print axioms ConsumerFc.valid
#print axioms ConsumerFc.necessity
#print axioms ConsumerFc.noConstant
#print axioms ConsumerFc.supply
#print axioms ConsumerFc.negligible
#print axioms ConsumerFc.divergence
#print axioms ConsumerFc.criticalSlope
#print axioms ConsumerFc.marked_iff
#print axioms ConsumerFc.minimum
#print axioms ConsumerFc.split
#print axioms ConsumerFc.coinTail
#print axioms ConsumerFc.coinGrowth
#print axioms ConsumerFc.boundedSubsequence
#print axioms ConsumerFc.deficit_nonneg
#print axioms ConsumerFc.transfer
#print axioms ConsumerFc.coinMinimum
#print axioms ConsumerFc.coinOutputLoss
#print axioms ConsumerFc.coinWindowFailure
#print axioms ConsumerFc.extraAdjacent
#print axioms ConsumerFc.compressed
#print axioms ConsumerFc.compressedShift
