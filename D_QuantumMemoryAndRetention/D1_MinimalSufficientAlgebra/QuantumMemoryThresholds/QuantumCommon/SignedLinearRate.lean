import QuantumCommon.SignedLinear

/-! A single linear-dimensional witness for any failure of the fixed-source
criterion, for every k. Nonorthogonality is encoded by a two-term Gram update. -/
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
    {X : τ → Matrix ι ι ℂ} {k : ℕ}

theorem linear_target_large (hx : ∀ i, IsQuantumState (X i)) (hk : 2 ≤ k)
    (hf : ¬ GeneratesCrossings X k) :
    ∃ Y : τ → Matrix τ τ ℂ, (∀ i, IsQuantumState (Y i)) ∧
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ∧
      ¬ Prepared X Y := by
  classical
  obtain ⟨S,T,hs,ht,hc,hn⟩ := failure_nonempty hf
  obtain ⟨D,hD,hi⟩ := side_factor S T
  have hw (i : τ) : SideSpace X D S T i ≠ ⊥ := by
    obtain ⟨v,hv,hne⟩ := state_range_nonzero (hx i)
    have h : SmallEdge X k {i} {i} := by
      refine ⟨by simpa using (show 1 ≤ k by omega),(crosses_self X {i}).mpr ⟨v,?_,hne⟩⟩
      simpa [InCommon] using hv
    obtain ⟨x,y,hx',_,he⟩ := side_space_cross hn h hD
    intro heq
    have hm := hx' i rfl
    rw [heq,Submodule.mem_bot] at hm
    exact he (by simp [hm])
  let R := {W : Submodule ℂ (τ → ℂ) // W ≠ ⊥}
  choose A ha ea using fun W : R => density_with_support W.val W.property
  let r : τ → R := fun i => ⟨SideSpace X D S T i,hw i⟩
  let Y := fun i => A (r i)
  have hy : ∀ i, IsQuantumState (Y i) := fun i => ha (r i)
  have ey : ∀ i, LinearMap.range (Y i).mulVecLin = SideSpace X D S T i := fun i => ea (r i)
  refine ⟨Y,hy,(local_prepared_iff hx hy).mpr ((local_tests_iff X Y hk).mpr ⟨?_,?_,?_⟩),?_⟩
  · intro i j he
    apply congrArg A
    apply Subtype.ext
    change SideSpace X D S T i = SideSpace X D S T j
    exact le_antisymm (side_mono (by rw [he])) (side_mono (by rw [he]))
  · intro i j h
    rw [ey,ey]
    exact side_mono h
  · intro U V h
    exact (crosses_space ey U V).mpr (side_space_cross hn h hD)
  · intro hp
    have hy' := ((prepared_iff_tests hx hy).mp hp).2.2 S T hc
    exact side_space_failure hs ht hD hi ((crosses_space ey S T).mp hy')

theorem linear_target_small [Nonempty τ] (hx : ∀ i, IsQuantumState (X i)) (hk : k ≤ 1)
    (hf : ¬ OrthogonalRows X) :
    ∃ Y : τ → Matrix τ τ ℂ, (∀ i, IsQuantumState (Y i)) ∧
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ∧
      ¬ Prepared X Y := by
  let Y := fun i : τ => single i i (1:ℂ)
  have hy : ∀ i, IsQuantumState (Y i) := fun i =>
    ⟨by simpa [Y] using Matrix.posSemidef_self_mul_conjTranspose (single i i (1:ℂ)),
     Matrix.trace_single_eq_same _ _⟩
  have hz (i p : τ) (hp : p ≠ i) {v : τ → ℂ} (hv : v ∈ LinearMap.range (Y i).mulVecLin) :
      v p = 0 := by
    obtain ⟨x,rfl⟩ := hv
    simp [Y,Matrix.mulVec,dotProduct,hp.symm]
  refine ⟨Y,hy,local_prepared_unary hx hy hk,fun h => hf ?_⟩
  intro i j hc
  obtain ⟨v,w,hv,hw,hn⟩ := ((prepared_iff_tests hx hy).mp h).2.2 _ _ hc
  by_contra hne
  apply hn
  apply Finset.sum_eq_zero
  intro p _
  by_cases he : p = i
  · subst p
    simp [hz j i hne (hw j rfl)]
  · simp [hz i p he (hv i rfl)]

theorem linear_target [Nonempty τ] (hx : ∀ i, IsQuantumState (X i)) (hf : ¬ SourceCriterion X k) :
    ∃ Y : τ → Matrix τ τ ℂ, (∀ i, IsQuantumState (Y i)) ∧
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ∧
      ¬ Prepared X Y := by
  unfold SourceCriterion at hf
  split at hf
  · exact linear_target_small hx (by assumption) hf
  · exact linear_target_large hx (by omega) hf

variable {h a : ℕ} {P : Experiment h a}

/-- A target of dimension h always suffices for any failure over h labels. -/
theorem fixed_source_linear_failure_iff (hp : IsValidExperiment P) (k : ℕ) :
    ¬ FixedSourceRateTest P k ↔ ∃ Q : Experiment h h, IsValidExperiment Q ∧
      (∀ T : Finset (Fin h), T.card ≤ k → 0 < subsetAsymptoticRate T P Q) ∧
      unassistedAsymptoticRate P Q = 0 := by
  constructor
  · intro hn
    have hh : 1 < h := lt_of_not_ge fun he => hn (fixed_source_at_most_one hp he k)
    have : NeZero h := ⟨by omega⟩
    obtain ⟨Q,hq,hl,he⟩ := linear_target ((center_valid_iff P).mp hp)
      (mt (fixed_source_rate_iff hp k).mpr hn)
    have hv := (center_valid_iff Q).mpr hq
    refine ⟨Q,hv,(local_rate_iff hp hv).mpr hl,le_antisymm (le_of_not_gt ?_) bot_le⟩
    intro hr
    exact he ((ordinary_positive_iff hp hv).mp hr)
  · rintro ⟨Q,hq,hl,he⟩ H
    have hh : 0 < h := by
      by_contra! hn
      have ht : (Finset.univ : Finset (Fin h)).card ≤ k := by simp; omega
      obtain ⟨n,hp',Φ,hΦ⟩ := (subset_positive_prepared_iff hp hq _).mp (hl _ ht)
      have hg := (ordinary_positive_iff hp hq).mpr
        ⟨n,hp',Φ,fun i => hΦ ⟨i,Finset.mem_univ _⟩⟩
      exact hg.ne he.symm
    exact (H hh Q hq hl).ne he.symm

end QuantumCommon
