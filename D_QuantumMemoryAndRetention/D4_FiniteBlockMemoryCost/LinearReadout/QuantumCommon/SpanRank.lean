import QuantumCommon.SpanPhysical

/-! Witness bounds depending only on the ranks of the individual targets. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Module
variable {τ ι ο : Type} [Fintype ι] [Fintype ο]

/-- Start with one row. Each further indispensable row removes a dimension
inside this first support, independently of the ambient dimension. -/
theorem joint_rank_compress (Y : τ → Matrix ο ο ℂ) (S : Set τ) {r : ℕ}
    (hr : ∀ i, (Y i).rank ≤ r) :
    ∃ U ⊆ S, U.Finite ∧ jointSpace Y U = jointSpace Y S ∧
      U.ncard ≤ r+1 ∧ (U.ncard ≤ r ∨ jointSpace Y S = ⊥) := by
  rcases Set.eq_empty_or_nonempty S with he | ⟨i,hi⟩
  · exact ⟨S,Set.Subset.rfl,he ▸ Set.finite_empty,rfl,by simp [he],Or.inl (by simp [he])⟩
  have hs : jointSpace Y {i} = LinearMap.range (Y i).mulVecLin := by
    ext v
    change InCommon Y {i} v ↔ _
    simp [InCommon]
  have hb : finrank ℂ (jointSpace Y {i}) ≤ r := by rw [hs]; exact hr i
  obtain ⟨U,hu,hf,hj,hc⟩ := joint_compress_from Y S r {i} (Set.singleton_subset_iff.mpr hi) (Set.finite_singleton _) hb
  rw [Set.ncard_singleton] at hc
  refine ⟨U,hu,hf,hj,by omega,?_⟩
  by_cases hk : finrank ℂ (jointSpace Y S) = 0
  · exact Or.inr (Submodule.finrank_eq_zero.mp hk)
  · exact Or.inl (by omega)

theorem rank_bad_pair {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {r : ℕ} (hr : ∀ i, (Y i).rank ≤ r) {S T : Set τ} (hx : Crosses X S T) (hy : ¬ Crosses Y S T) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.Finite ∧ V.Finite ∧
      U.ncard + V.ncard ≤ max 2 (2*r) ∧
      Crosses X U V ∧ ¬ Crosses Y U V := by
  refine compressed_bad_pair (r := r) (by omega) ?_ hx hy
  intro A
  obtain ⟨U,hu,hf,he,hc,ha⟩ := joint_rank_compress Y A hr
  exact ⟨U,hu,hf,he,by omega,ha⟩

theorem rank_cross_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) {r : ℕ} (hr : ∀ i, (Y i).rank ≤ r) :
    (∀ S T, Crosses X S T → Crosses Y S T) ↔
    (∀ S T : Set τ, S.Finite → T.Finite →
      S.ncard + T.ncard ≤ max 2 (2*r) →
      Crosses X S T → Crosses Y S T) := by
  refine ⟨fun hc S T _ _ _ => hc S T,?_⟩
  intro h S T hx
  by_contra hy
  obtain ⟨U,_,V,_,hu,hv,hsmall,hc,hn⟩ := rank_bad_pair hr hx hy
  exact hn (h U V hu hv hsmall hc)

/-- It suffices to test the induced experiments on small sets of labels. -/
theorem rank_support_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) {r : ℕ} (hr : ∀ i, (Y i).rank ≤ r) :
    SupportTests X Y ↔ ∀ U : Set τ, U.Finite →
      U.ncard ≤ max 2 (2*r) →
      SupportTests (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  exact support_restriction X Y (by omega) (rank_cross_iff X Y hr).mpr

variable [Fintype τ] [DecidableEq ι] [DecidableEq ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem prepared_rank_iff {r : ℕ} (hr : ∀ i, (Y i).rank ≤ r) (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ max 2 (2*r) →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  classical
  rw [prepared_iff_tests hx hy,rank_support_iff _ _ hr]
  constructor
  · intro h U hu
    exact prepare_of_tests (fun i => hx i) (fun i => hy i) (h U (Set.toFinite _) hu)
  · intro h U _ hu
    exact (prepared_iff_tests (fun i : ↥U => hx i) (fun i : ↥U => hy i)).mp (h U hu)

/-- For rank-one targets, pairwise positive rates suffice in any ambient dimension. -/
theorem prepared_pure_pairwise (hr : ∀ i, (Y i).rank ≤ 1) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ 2 →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) :=
  prepared_rank_iff hr hx hy


/-- Take the stronger of the single-row rank bound and ambient dimension bound. -/
theorem prepared_local_iff {r : ℕ} (hr : ∀ i, (Y i).rank ≤ r)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ max 2 (2 * min (Fintype.card ο - 1) r) →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  by_cases h : Fintype.card ο - 1 ≤ r
  · rw [min_eq_left h,show 2 * (Fintype.card ο - 1) = 2 * Fintype.card ο - 2 by omega]
    exact prepared_small_iff hx hy
  · rw [min_eq_right (by omega : r ≤ Fintype.card ο - 1)]
    exact prepared_rank_iff hr hx hy

open CatalystCenterPetz
variable {h a b : ℕ} {P : Experiment h a} {Q : Experiment h b}

theorem ordinary_positive_rank_iff {r : ℕ} (hr : ∀ i, (Q i).rank ≤ r)
    (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ max 2 (2 * min (b - 1) r) →
        0 < subsetAsymptoticRate T P Q := by
  apply positive_local_of_prepared hp hq
  simpa only [Fintype.card_fin] using
    prepared_local_iff hr ((center_valid_iff P).mp hp) ((center_valid_iff Q).mp hq)

theorem ordinary_zero_rank_iff {r : ℕ} (hr : ∀ i, (Q i).rank ≤ r)
    (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    unassistedAsymptoticRate P Q = 0 ↔
      ∃ T : Finset (Fin h), T.card ≤ max 2 (2 * min (b - 1) r) ∧
        subsetAsymptoticRate T P Q = 0 := by
  simpa only [not_forall, not_imp, exists_prop, nonpos_iff_eq_zero, not_lt]
    using not_congr (ordinary_positive_rank_iff hr hp hq)

end QuantumCommon

