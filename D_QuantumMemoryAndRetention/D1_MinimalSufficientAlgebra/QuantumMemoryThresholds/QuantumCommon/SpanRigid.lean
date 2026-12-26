import QuantumCommon.SpanRank
import QuantumCommon.CriticalFamily

/-! Rigidity of obstructions attaining the target rank bound. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Module
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {r : ℕ}

/-- A failed crossing in a minimal infeasible family involves every label. -/
theorem critical_union (h : CriticalFamily X Y) {S T : Set τ}
    (hx : Crosses X S T) (hy : ¬ Crosses Y S T) : S ∪ T = Set.univ := by
  classical
  by_contra hn
  let U := S ∪ T
  let e : ↥U → τ := Subtype.val
  have ht := ((prepared_iff_tests (fun i : ↥U => h.1 i) (fun i : ↥U => h.2.1 i)).mp
    (h.2.2.2 _ hn)).2.2 (e ⁻¹' S) (e ⁻¹' T)
  have hs : e '' (e ⁻¹' S) = S :=
    Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inl hi⟩,rfl⟩)
  have hu : e '' (e ⁻¹' T) = T :=
    Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inr hi⟩,rfl⟩)
  have h1 := crosses_image X e (e ⁻¹' S) (e ⁻¹' T)
  have h2 := crosses_image Y e (e ⁻¹' S) (e ⁻¹' T)
  rw [hs,hu] at h1 h2
  exact hy (h2.mp (ht (h1.mpr hx)))

theorem critical_count (h : CriticalFamily X Y) {S T : Set τ}
    (hx : Crosses X S T) (hy : ¬ Crosses Y S T) : Fintype.card τ ≤ S.ncard + T.ncard := by
  have hle := Set.ncard_union_le S T
  rwa [critical_union h hx hy,Set.ncard_univ,Nat.card_eq_fintype_card] at hle

omit [Fintype τ] [DecidableEq ι] [DecidableEq ο] in
theorem compress_failure {S T A B : Set τ} (hx : Crosses X S T)
    (hy : ¬ Crosses Y S T) (ha : A ⊆ S) (hb : B ⊆ T)
    (hea : jointSpace Y A = jointSpace Y S) (heb : jointSpace Y B = jointSpace Y T) :
    Crosses X A B ∧ ¬ Crosses Y A B := by
  refine ⟨crosses_weaken hx ha hb,?_⟩
  rintro ⟨v,w,hv,hw,hn⟩
  apply hy
  refine ⟨v,w,?_,?_,hn⟩
  · change v ∈ jointSpace Y S
    rw [← hea]
    exact hv
  · change w ∈ jointSpace Y T
    rw [← heb]
    exact hw

/-- A full-size obstruction cannot lose a nonzero common support:
vanishing would already be visible on at most r+1 labels. -/
theorem critical_nonzero (h : CriticalFamily X Y) (hr : ∀ i, (Y i).rank ≤ r)
    (hc : r+1 < Fintype.card τ) {S T : Set τ} (hx : Crosses X S T) : jointSpace Y S ≠ ⊥ := by
  obtain ⟨U,hu,_,heu,hnu,_⟩ := joint_rank_compress Y S hr
  intro hz
  have hn : ¬ Crosses Y U ∅ := by
    rintro ⟨v,w,hv,_,hne⟩
    have hm : v ∈ jointSpace Y U := hv
    rw [heu,hz,Submodule.mem_bot] at hm
    exact hne (by simp [hm])
  have hl := critical_count h (crosses_weaken hx hu (Set.empty_subset _)) hn
  rw [Set.ncard_empty] at hl
  omega

omit [Fintype τ] [DecidableEq ι] in
theorem crosses_flip {S T : Set τ} (h : Crosses X S T) : Crosses X T S := by
  obtain ⟨v,w,hv,hw,hn⟩ := h
  refine ⟨w,v,hw,hv,fun he => hn ?_⟩
  rw [star_dotProduct,he,star_zero]

theorem critical_partition (h : CriticalFamily X Y) (hr : ∀ i, (Y i).rank ≤ r)
    (h2 : 2 ≤ r) (hc : Fintype.card τ = 2*r) {S T : Set τ}
    (hx : Crosses X S T) (hy : ¬ Crosses Y S T) :
    ∃ U ⊆ S, ∃ V ⊆ T, U ∪ V = Set.univ ∧ Disjoint U V ∧ U.ncard = r ∧ V.ncard = r ∧
      Crosses X U V ∧ ¬ Crosses Y U V := by
  obtain ⟨U,hu,_,heu,_,hnu⟩ := joint_rank_compress Y S hr
  obtain ⟨V,hv,_,hev,_,hnv⟩ := joint_rank_compress Y T hr
  have hua := hnu.resolve_right (critical_nonzero h hr (by omega) hx)
  have hva := hnv.resolve_right (critical_nonzero h hr (by omega) (crosses_flip hx))
  obtain ⟨hX,hY⟩ := compress_failure hx hy hu hv heu hev
  have hcov := critical_union h hX hY
  have hn := critical_count h hX hY
  refine ⟨U,hu,V,hv,hcov,?_,by omega,by omega,hX,hY⟩
  apply (Set.ncard_union_eq_iff).mp
  rw [hcov,Set.ncard_univ,Nat.card_eq_fintype_card]
  omega

omit [Fintype τ] [DecidableEq ο] in
/-- Replacing a selected subfamily by one defining the same joint support
does not change the joint support of its ambient family. -/
theorem joint_replace (Y : τ → Matrix ο ο ℂ) {A B U : Set τ} (ha : A ⊆ U)
    (hb : B ⊆ A) (he : jointSpace Y B = jointSpace Y A) :
    jointSpace Y ((U \ A) ∪ B) = jointSpace Y U := by
  apply le_antisymm
  · intro v hv i hi
    by_cases hm : i ∈ A
    · have hvb : v ∈ jointSpace Y B :=
        fun j hj => hv j (Or.inr hj)
      rw [he] at hvb
      exact hvb i hm
    · exact hv i (Or.inl ⟨hi,hm⟩)
  · exact joint_mono Y (Set.union_subset Set.sdiff_subset (hb.trans ha))

theorem critical_flag (h : CriticalFamily X Y) (hr : ∀ i, (Y i).rank ≤ r)
    (h2 : 2 ≤ r) (hc : Fintype.card τ = 2*r) {U V : Set τ}
    (hu : U.ncard = r) (hv : V.ncard = r)
    (hx : Crosses X U V) (hy : ¬ Crosses Y U V)
    (A : Set τ) (ha : A ⊆ U) (hne : A.Nonempty) :
    A.ncard + finrank ℂ (jointSpace Y A) = r+1 := by
  have full (B : Set τ) (hb : B ⊆ U) (he : jointSpace Y B = jointSpace Y U) :
      r ≤ B.ncard := by
    obtain ⟨hx',hy'⟩ := compress_failure hx hy hb Set.Subset.rfl he rfl
    have := critical_count h hx' hy'
    omega
  obtain ⟨B,hb,_,he,hk⟩ :=
    joint_compress_from Y U _ A ha (Set.toFinite _) le_rfl
  have hl := full B hb he
  have ht : finrank ℂ (jointSpace Y U) ≠ 0 :=
    fun he => critical_nonzero h hr (by omega) hx (Submodule.finrank_eq_zero.mp he)
  obtain ⟨i,hi⟩ := hne
  have hs : jointSpace Y {i} = LinearMap.range (Y i).mulVecLin := by
    ext v
    change InCommon Y {i} v ↔ _
    simp [InCommon]
  have h0 : finrank ℂ (jointSpace Y {i}) ≤ r := by rw [hs]; exact hr i
  obtain ⟨C,hc',_,he',hk'⟩ :=
    joint_compress_from Y A r {i} (Set.singleton_subset_iff.mpr hi) (Set.finite_singleton _) h0
  rw [Set.ncard_singleton] at hk'
  have hfull := full _ (Set.union_subset Set.sdiff_subset (hc'.trans ha))
    (joint_replace Y ha hc' he')
  have hlt := Set.ncard_union_le (U \ A) C
  have hsub := Set.ncard_sdiff_add_ncard_of_subset ha
  omega

/-- A minimal obstruction on more than two labels must fail the crossing test. -/
theorem critical_exists_bad (h : CriticalFamily X Y) (hc : 2 < Fintype.card τ) :
    ∃ S T, Crosses X S T ∧ ¬ Crosses Y S T := by
  classical
  by_contra hn
  apply h.2.2.1
  apply prepare_of_tests h.1 h.2.1
  have two (i j : τ) : SupportTests (fun k : ↥({i,j} : Set τ) => X k)
      (fun k : ↥({i,j} : Set τ) => Y k) := by
    have hlt := Set.ncard_insert_le i ({j} : Set τ)
    rw [Set.ncard_singleton] at hlt
    have hne : ({i,j} : Set τ) ≠ Set.univ := by
      intro he
      rw [he, Set.ncard_univ,Nat.card_eq_fintype_card] at hlt
      omega
    exact (prepared_iff_tests (fun k : ↥({i,j} : Set τ) => h.1 k)
      (fun k : ↥({i,j} : Set τ) => h.2.1 k)).mp (h.2.2.2 _ hne)
  refine ⟨fun i j => (two i j).1 ⟨i,by simp⟩ ⟨j,by simp⟩,
    fun i j => (two i j).2.1 ⟨i,by simp⟩ ⟨j,by simp⟩,?_⟩
  intro S T hx
  exact Classical.byContradiction fun hy => hn ⟨S,T,hx,hy⟩

/-- Extremal obstructions split into two equal disjoint sides, with
a fixed dimension for each of the nonempty subintersections. -/
theorem critical_rigidity (h : CriticalFamily X Y) (hr : ∀ i, (Y i).rank ≤ r)
    (h2 : 2 ≤ r) (hc : Fintype.card τ = 2*r) :
    ∃ U V : Set τ, U ∪ V = Set.univ ∧ Disjoint U V ∧ U.ncard = r ∧ V.ncard = r ∧
      Crosses X U V ∧ ¬ Crosses Y U V ∧
      (∀ A ⊆ U, A.Nonempty → A.ncard + finrank ℂ (jointSpace Y A) = r+1) ∧
      (∀ A ⊆ V, A.Nonempty → A.ncard + finrank ℂ (jointSpace Y A) = r+1) := by
  obtain ⟨S,T,hx,hy⟩ := critical_exists_bad h (by omega)
  obtain ⟨U,_,V,_,hcov,hd,hu,hv,hxx,hyy⟩ := critical_partition h hr h2 hc hx hy
  exact ⟨U,V,hcov,hd,hu,hv,hxx,hyy,critical_flag h hr h2 hc hu hv hxx hyy,
    critical_flag h hr h2 hc hv hu (crosses_flip hxx) (fun he => hyy (crosses_flip he))⟩

theorem critical_rank_exact (h : CriticalFamily X Y) (hr : ∀ i, (Y i).rank ≤ r)
    (h2 : 2 ≤ r) (hc : Fintype.card τ = 2*r) (i : τ) : (Y i).rank = r := by
  obtain ⟨U,V,hcov,_,_,_,_,_,hU,hV⟩ := critical_rigidity h hr h2 hc
  have he : ({i} : Set τ).ncard + finrank ℂ (jointSpace Y {i}) = r+1 := by
    rcases hcov.symm.subset (Set.mem_univ i) with hu|hv
    · exact hU _ (Set.singleton_subset_iff.mpr hu) (Set.singleton_nonempty _)
    · exact hV _ (Set.singleton_subset_iff.mpr hv) (Set.singleton_nonempty _)
  have hs : jointSpace Y {i} = LinearMap.range (Y i).mulVecLin := by
    ext v
    change InCommon Y {i} v ↔ _
    simp [InCommon]
  rw [hs, Set.ncard_singleton] at he
  change finrank ℂ (LinearMap.range (Y i).mulVecLin) = r
  omega

end QuantumCommon
