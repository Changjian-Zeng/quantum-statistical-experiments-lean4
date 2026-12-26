import QuantumCommon.SignedUniversalCore

/-! A crossing of the auxiliary spaces has a shared nonzero coordinate.
The endpoint constraints at that coordinate recover a local crossing. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {τ ι : Type} [Fintype τ] [Fintype ι]
    {X : τ → Matrix ι ι ℂ} {k : ℕ} {S T U V : Set τ}

omit [Fintype τ] in
theorem edge_endpoint {x : EdgeCoords τ → ℂ} (hs : S.Nonempty)
    (hm : ∀ i ∈ S, x ∈ EdgeSpace X k i) (hx : x (U,V) ≠ 0) :
    SmallEdge X k U V ∧ ∃ A ∈ ({U,V} : Set (Set τ)), ∀ i ∈ S, BelowRow X A i := by
  obtain ⟨i,hi⟩ := hs
  have he : SmallEdge X k U V := by
    by_contra hn
    exact hx ((hm i hi).1 U V hn)
  have hd : ∃ A ∈ ({U,V} : Set (Set τ)), x (A,A) ≠ 0 := by
    by_cases hu : x (U,U) = 0
    · refine ⟨V,by simp,fun hv => ?_⟩
      have h := (hm i hi).2.1 U V he
      rw [hu,hv,zero_add] at h
      exact (mul_ne_zero two_ne_zero hx) h
    · exact ⟨U,by simp,hu⟩
  obtain ⟨A,hA,hd⟩ := hd
  refine ⟨he,A,hA,fun j hj => ?_⟩
  by_contra hn
  exact hd ((hm j hj).2.2 A hn)

theorem edge_space_extract (h : SharpCross (EdgeSpace X k) S T)
    (hx : Crosses X S T) : GeneratedCross X k S T := by
  obtain ⟨x,y,hx',hy,hn⟩ := h
  obtain ⟨⟨U,V⟩,_,hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hu : x (U,V) ≠ 0 := fun he => hxy (by simp [he])
  have hv : y (U,V) ≠ 0 := fun he => hxy (by simp [he])
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rcases T.eq_empty_or_nonempty with rfl|ht
    · exact ⟨∅,∅,⟨by simp,hx⟩,by simp,by simp⟩
    obtain ⟨he,A,hA,hB⟩ := edge_endpoint ht hy hv
    exact ⟨A,A,he.clique A hA A hA,by simp,hB⟩
  obtain ⟨he,A,hA,hB⟩ := edge_endpoint hs hx' hu
  rcases T.eq_empty_or_nonempty with rfl|ht
  · exact ⟨A,A,he.clique A hA A hA,hB,by simp⟩
  obtain ⟨_,B,hC,hD⟩ := edge_endpoint ht hy hv
  exact ⟨A,B,he.clique A hA B hC,hB,hD⟩

theorem edge_space_cross (h : GeneratedCross X k S T) :
    SharpCross (EdgeSpace X k) S T := by
  obtain ⟨U,V,hu,hs,ht⟩ := h
  exact ⟨edgeVec X k U,edgeVec X k V,fun i hi => edgeVec_mem (hs i hi),
    fun i hi => edgeVec_mem (ht i hi),edgeVec_cross hu⟩

omit [Fintype τ] in
theorem SmallEdge.generated (h : SmallEdge X k U V) : GeneratedCross X k U V :=
  ⟨U,V,h,fun i hi => ⟨i,hi,le_rfl⟩,fun i hi => ⟨i,hi,le_rfl⟩⟩

theorem edge_space_nonzero [DecidableEq ι]
    (hx : ∀ i, IsQuantumState (X i)) (hk : 1 ≤ k) (i : τ) :
    EdgeSpace X k i ≠ ⊥ := by
  obtain ⟨v,hv,hne⟩ := state_range_nonzero (hx i)
  have h : SmallEdge X k {i} {i} := by
    refine ⟨by simpa using hk,(crosses_self X {i}).mpr ⟨v,?_,hne⟩⟩
    simpa [InCommon] using hv
  obtain ⟨x,y,hx',_,hn⟩ := edge_space_cross h.generated
  intro he
  have hm := hx' i rfl
  rw [he,Submodule.mem_bot] at hm
  exact hn (by simp [hm])

end QuantumCommon
