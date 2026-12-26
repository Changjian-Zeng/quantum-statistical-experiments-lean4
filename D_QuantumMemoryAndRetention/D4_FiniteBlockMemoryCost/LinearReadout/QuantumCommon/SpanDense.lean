import QuantumCommon.SpanGeometry

/-! Large input ranks reduce the tests to one global intersection plus pairs. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Module
variable {τ ι ο : Type} [Fintype ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {r s k : ℕ}

/-- Intersection codimension is bounded by the sum of row codimensions.
Here a single uniform bound Fintype.card ι - s suffices. -/
theorem joint_codim_le (hs : ∀ i, s ≤ (X i).rank) (S : Set τ) (hf : S.Finite) :
    Fintype.card ι ≤ finrank ℂ (jointSpace X S) + S.ncard * (Fintype.card ι - s) := by
  induction S, hf using Set.Finite.induction_on with
  | empty =>
    have he : jointSpace X ∅ = ⊤ := eq_top_iff.mpr fun _ _ _ h => False.elim h
    rw [he,finrank_top,Module.finrank_pi]
    omega
  | @insert i S hi hf ih =>
    have h1 : s ≤ finrank ℂ (jointSpace X {i}) := by rw [joint_single]; exact hs i
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (jointSpace X {i}) (jointSpace X S)
    have h3 := (jointSpace X {i} ⊔ jointSpace X S).finrank_le
    rw [Module.finrank_pi] at h3
    rw [← joint_union, Set.singleton_union] at h2
    rw [Set.ncard_insert_of_notMem hi hf,Nat.add_mul,one_mul]
    omega

theorem dense_source_crosses (hs : ∀ i, s ≤ (X i).rank)
    (hd : k * (Fintype.card ι - s) < Fintype.card ι)
    (S : Set τ) (hf : S.Finite) (hn : S.ncard ≤ k) : Crosses X S ∅ := by
  have h := joint_codim_le hs S hf
  have hle := Nat.mul_le_mul_right (Fintype.card ι - s) hn
  have hne : jointSpace X S ≠ ⊥ :=
    fun he => (show finrank ℂ (jointSpace X S) ≠ 0 by omega)
      (Submodule.finrank_eq_zero.mpr he)
  exact (crosses_empty X S).mpr ((crosses_self X S).mpr
    ((jointSpace X S).ne_bot_iff.mp hne))

/-- Even when every target is full rank, compression by the ambient
dimension remains valid. No lower bound on the output dimension is needed. -/
theorem joint_target_compress (hr : ∀ i, (Y i).rank ≤ r) :
    ∃ S : Set τ, S.Finite ∧ jointSpace Y S = jointSpace Y Set.univ ∧
      S.ncard ≤ min (Fintype.card ο - 1) r + 1 := by
  by_cases h : Fintype.card ο - 1 ≤ r
  · obtain ⟨S,_,hf,he,hn⟩ := joint_compress Y Set.univ
    exact ⟨S,hf,he,by omega⟩
  · obtain ⟨S,_,hf,he,hn,_⟩ := joint_rank_compress Y Set.univ hr
    exact ⟨S,hf,he,by omega⟩

/-- In the dense regime the entire family of crossing tests is equivalent
to one common nonzero vector on the target, witnessed via a small subset. -/
theorem dense_common_iff (hs : ∀ i, s ≤ (X i).rank) (hr : ∀ i, (Y i).rank ≤ r)
    (hd : (min (Fintype.card ο - 1) r + 1) * (Fintype.card ι - s) < Fintype.card ι) :
    (∀ S : Set τ, S.Finite → S.ncard ≤ min (Fintype.card ο - 1) r + 1 →
      Crosses X S ∅ → Crosses Y S ∅) ↔
    ∃ v, InCommon Y Set.univ v ∧ v ≠ 0 := by
  constructor
  · intro ht
    obtain ⟨S,hf,he,hn⟩ := joint_target_compress hr
    have hc := ht _ hf hn (dense_source_crosses hs hd S hf hn)
    obtain ⟨v,hv,hne⟩ := (crosses_self Y S).mp ((crosses_empty Y S).mp hc)
    refine ⟨v,?_,hne⟩
    change v ∈ jointSpace Y Set.univ
    rw [← he]
    exact hv
  · rintro ⟨v,hv,hne⟩ S _ _ _
    exact crosses_weaken ((crosses_self Y Set.univ).mpr ⟨v,hv,hne⟩)
      (Set.subset_univ _) (Set.subset_univ _)

theorem dense_support_iff (hs : ∀ i, s ≤ (X i).rank) (hr : ∀ i, (Y i).rank ≤ r)
    (hd : (min (Fintype.card ο - 1) r + 1) * (Fintype.card ι - s) < Fintype.card ι) :
    SupportTests X Y ↔
      (∀ i j, X i = X j → Y i = Y j) ∧
      (∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
        LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) ∧
      ∃ v, InCommon Y Set.univ v ∧ v ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,(dense_common_iff hs hr hd).mp (fun S _ _ => h.2.2 S ∅)⟩
  · rintro ⟨he,hi,v,hv,hne⟩
    exact ⟨he,hi,fun S T _ =>
      crosses_weaken ((crosses_self Y Set.univ).mpr ⟨v,hv,hne⟩)
        (Set.subset_univ _) (Set.subset_univ _)⟩

theorem dense_support_local_iff (hs : ∀ i, s ≤ (X i).rank) (hr : ∀ i, (Y i).rank ≤ r)
    (hd : (min (Fintype.card ο - 1) r + 1) * (Fintype.card ι - s) < Fintype.card ι) :
    SupportTests X Y ↔ ∀ U : Set τ, U.Finite →
      U.ncard ≤ max 2 (min (Fintype.card ο - 1) r + 1) →
      SupportTests (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  apply support_restriction X Y (by omega)
  intro ht S T _
  obtain ⟨v,hv,hne⟩ := (dense_common_iff hs hr hd).mp
    (fun U hf hn => ht U ∅ hf Set.finite_empty (by rw [Set.ncard_empty];omega))
  exact crosses_weaken ((crosses_self Y Set.univ).mpr ⟨v,hv,hne⟩)
    (Set.subset_univ _) (Set.subset_univ _)

variable [Fintype τ] [DecidableEq ι] [DecidableEq ο]

theorem prepared_dense_iff (hs : ∀ i, s ≤ (X i).rank) (hr : ∀ i, (Y i).rank ≤ r)
    (hd : (min (Fintype.card ο - 1) r + 1) * (Fintype.card ι - s) < Fintype.card ι)
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ max 2 (min (Fintype.card ο - 1) r + 1) →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  classical
  rw [prepared_iff_tests hx hy,dense_support_local_iff hs hr hd]
  constructor
  · intro h U hu
    exact prepare_of_tests (fun i => hx i) (fun i => hy i) (h U (Set.toFinite _) hu)
  · intro h U _ hu
    exact (prepared_iff_tests (fun i : ↥U => hx i) (fun i : ↥U => hy i)).mp (h U hu)

open CatalystCenterPetz
variable {h a b : ℕ} {P : Experiment h a} {Q : Experiment h b}

theorem ordinary_positive_dense_iff (hs : ∀ i, s ≤ (P i).rank) (hr : ∀ i, (Q i).rank ≤ r)
    (hd : (min (b - 1) r + 1) * (a - s) < a) (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ max 2 (min (b - 1) r + 1) →
        0 < subsetAsymptoticRate T P Q := by
  apply positive_local_of_prepared hp hq
  simpa only [Fintype.card_fin] using
    prepared_dense_iff hs hr (by simpa only [Fintype.card_fin] using hd)
      ((center_valid_iff P).mp hp) ((center_valid_iff Q).mp hq)

theorem ordinary_zero_dense_iff (hs : ∀ i, s ≤ (P i).rank) (hr : ∀ i, (Q i).rank ≤ r)
    (hd : (min (b - 1) r + 1) * (a - s) < a) (hp : IsValidExperiment P) (hq : IsValidExperiment Q) :
    unassistedAsymptoticRate P Q = 0 ↔
      ∃ T : Finset (Fin h), T.card ≤ max 2 (min (b - 1) r + 1) ∧
        subsetAsymptoticRate T P Q = 0 := by
  simpa only [not_forall,not_imp,exists_prop,nonpos_iff_eq_zero,not_lt]
    using not_congr (ordinary_positive_dense_iff hs hr hd hp hq)

end QuantumCommon
