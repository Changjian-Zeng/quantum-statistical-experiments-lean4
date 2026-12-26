import QuantumCommon.SpanPhysical

/-! Two-row tests suffice for any source where intersecting supports are
nested. This includes mixtures of pure and faithful rows in every dimension
and all qubit sources. There is no restriction on the target dimension. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Module
variable {τ ι ο : Type} [Fintype ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

/-- Only a nonzero *intersection* forces comparability. No condition is
imposed on disjoint, potentially nonorthogonal, supports. -/
def NestedIntersections (X : τ → Matrix ι ι ℂ) : Prop :=
  ∀ i j (v : ι → ℂ), v ≠ 0 → v ∈ LinearMap.range (X i).mulVecLin →
    v ∈ LinearMap.range (X j).mulVecLin →
    LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin ∨
    LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin

theorem nested_of_line_or_full
    (hh : ∀ i, finrank ℂ (LinearMap.range (X i).mulVecLin) ≤ 1 ∨
      LinearMap.range (X i).mulVecLin = ⊤) : NestedIntersections X := by
  intro i j v hn hi hj
  rcases hh i with hd|he
  · left
    let A := LinearMap.range (X i).mulVecLin
    let B := LinearMap.range (X j).mulVecLin
    have hpos : 0 < finrank ℂ (A ⊓ B : Submodule ℂ (ι → ℂ)) := by
      by_contra! hc
      have hm : v ∈ (A ⊓ B : Submodule ℂ (ι → ℂ)) := ⟨hi,hj⟩
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hc),Submodule.mem_bot] at hm
      exact hn hm
    have heq : (A ⊓ B : Submodule ℂ (ι → ℂ)) = A := by
      apply (inf_le_left (a := A) (b := B)).eq_of_not_lt
      intro hlt
      have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
      change finrank ℂ A ≤ 1 at hd
      omega
    exact inf_eq_left.mp heq
  · exact Or.inr (he.symm ▸ le_top)

theorem nested_qubit (X : τ → Matrix ι ι ℂ) (hd : Fintype.card ι ≤ 2) :
    NestedIntersections X := by
  apply nested_of_line_or_full
  intro i
  by_cases h : LinearMap.range (X i).mulVecLin = ⊤
  · exact Or.inr h
  left
  have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,Module.finrank_pi] at this
  omega

variable [Fintype τ]

theorem NestedIntersections.smallest (h : NestedIntersections X)
    {S : Set τ} {v : ι → ℂ} (hv : InCommon X S v) (hn : v ≠ 0) :
    ∃ U ⊆ S, U.ncard ≤ 1 ∧ ∀ i ∈ S, ∃ j ∈ U,
      LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨j,hj,hm⟩ := Finset.exists_min_image S.toFinset
      (fun k => finrank ℂ (LinearMap.range (X k).mulVecLin)) ⟨a,Set.mem_toFinset.mpr ha⟩
    have hj' := Set.mem_toFinset.mp hj
    refine ⟨{j},Set.singleton_subset_iff.mpr hj',by simp,fun i hi => ⟨j,rfl,?_⟩⟩
    rcases h j i v hn (hv j hj') (hv i hi) with hle|hle
    · exact hle
    · by_contra hc
      exact (not_lt_of_ge (hm i (Set.mem_toFinset.mpr hi)))
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hc))
  · exact ⟨∅,Set.empty_subset _,by simp,fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem nested_support_iff (hn : NestedIntersections X) :
    SupportTests X Y ↔ ∀ U : Set τ, U.ncard ≤ 2 →
      SupportTests (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  refine ⟨fun h U _ => support_tests_pullback h Subtype.val,?_⟩
  intro h
  have two (i j : τ) : SupportTests (fun k : ↥({i,j} : Set τ) => X k)
      (fun k : ↥({i,j} : Set τ) => Y k) := by
    apply h
    have hlt := Set.ncard_insert_le i ({j} : Set τ)
    rw [Set.ncard_singleton] at hlt
    omega
  have hmono (i j : τ) : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin :=
    (two i j).2.1 ⟨i,by simp⟩ ⟨j,by simp⟩
  refine ⟨fun i j => (two i j).1 ⟨i,by simp⟩ ⟨j,by simp⟩,hmono,?_⟩
  rintro S T ⟨v,w,hv,hw,hwv⟩
  obtain ⟨A,ha,na,ma⟩ := hn.smallest hv (fun he => hwv (by simp [he]))
  obtain ⟨B,hb,nb,mb⟩ := hn.smallest hw (fun he => hwv (by simp [he]))
  let U := A ∪ B
  have hu : U.ncard ≤ 2 := (Set.ncard_union_le A B).trans (by omega)
  let e : ↥U → τ := Subtype.val
  have hs : e '' (e ⁻¹' A) = A :=
    Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inl hi⟩,rfl⟩)
  have ht : e '' (e ⁻¹' B) = B :=
    Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inr hi⟩,rfl⟩)
  have hxy := (h U hu).2.2 (e ⁻¹' A) (e ⁻¹' B)
  have h1 := crosses_image X e (e ⁻¹' A) (e ⁻¹' B)
  have h2 := crosses_image Y e (e ⁻¹' A) (e ⁻¹' B)
  rw [hs,ht] at h1 h2
  have hab : Crosses X A B := crosses_weaken ⟨v,w,hv,hw,hwv⟩ ha hb
  obtain ⟨p,q,hp,hq,hpq⟩ := h2.mp (hxy (h1.mpr hab))
  refine ⟨p,q,?_,?_,hpq⟩
  · intro i hi
    obtain ⟨j,hj,hle⟩ := ma i hi
    exact hmono j i hle (hp j hj)
  · intro i hi
    obtain ⟨j,hj,hle⟩ := mb i hi
    exact hmono j i hle (hq j hj)

variable [DecidableEq ι] [DecidableEq ο]

theorem prepared_nested_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hn : NestedIntersections X) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ 2 →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) := by
  classical
  rw [prepared_iff_tests hx hy,nested_support_iff hn]
  constructor
  · intro h U hu
    exact prepare_of_tests (fun i => hx i) (fun i => hy i) (h U hu)
  · intro h U hu
    exact (prepared_iff_tests (fun i : ↥U => hx i) (fun i : ↥U => hy i)).mp (h U hu)

theorem prepared_qubit_source_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hd : Fintype.card ι ≤ 2) :
    Prepared X Y ↔ ∀ U : Set τ, U.ncard ≤ 2 →
      Prepared (fun i : ↥U => X i) (fun i : ↥U => Y i) :=
  prepared_nested_iff hx hy (nested_qubit X hd)

open CatalystCenterPetz
variable {h a b : ℕ} {P : Experiment h a} {Q : Experiment h b}

theorem ordinary_positive_nested_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q)
    (hn : NestedIntersections P) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ 2 → 0 < subsetAsymptoticRate T P Q := by
  classical
  have hs := prepared_nested_iff ((center_valid_iff P).mp hp) ((center_valid_iff Q).mp hq) hn
  rw [ordinary_positive_iff hp hq]
  change Prepared P Q ↔ _
  rw [hs]
  constructor
  · intro h T ht
    apply (subset_positive_prepared_iff hp hq T).mpr
    exact h (↑T) (by simpa using ht)
  · intro H S hs
    have ht := (subset_positive_prepared_iff hp hq S.toFinset).mp
      (H _ (by rw [← Set.ncard_coe_finset, Set.coe_toFinset];exact hs))
    obtain ⟨n,hn,Φ,hΦ⟩ := ht
    exact ⟨n,hn,Φ,fun i => hΦ ⟨i.val, Set.mem_toFinset.mpr i.property⟩⟩

theorem ordinary_positive_qubit_source_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q)
    (ha : a ≤ 2) :
    0 < unassistedAsymptoticRate P Q ↔
      ∀ T : Finset (Fin h), T.card ≤ 2 → 0 < subsetAsymptoticRate T P Q :=
  ordinary_positive_nested_iff hp hq (nested_qubit P (by simpa using ha))

theorem ordinary_zero_qubit_source_iff (hp : IsValidExperiment P) (hq : IsValidExperiment Q)
    (ha : a ≤ 2) :
    unassistedAsymptoticRate P Q = 0 ↔
      ∃ T : Finset (Fin h), T.card ≤ 2 ∧ subsetAsymptoticRate T P Q = 0 := by
  simpa only [not_forall, not_imp, exists_prop, nonpos_iff_eq_zero, not_lt]
    using not_congr (ordinary_positive_qubit_source_iff hp hq ha)

end QuantumCommon
