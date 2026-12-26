import QuantumCommon.SignedLinearCore

/-! A failed crossing forces each small crossing to omit a label on one
and the same side at both endpoints. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Classical
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι]
    {X : τ → Matrix ι ι ℂ} {k : ℕ} {S T U V : Set τ} {D : Matrix τ τ ℂ}

omit [DecidableEq τ] [Fintype τ] in
theorem failure_nonempty (hf : ¬ GeneratesCrossings X k) :
    ∃ S T, S.Nonempty ∧ T.Nonempty ∧ Crosses X S T ∧ ¬ GeneratedCross X k S T := by
  unfold GeneratesCrossings at hf
  push Not at hf
  obtain ⟨S,T,hc,hn⟩ := hf
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rcases T.eq_empty_or_nonempty with rfl|ht
    · exact (hn ⟨∅,∅,⟨by simp,hc⟩,by simp,by simp⟩).elim
    refine ⟨T,T,ht,ht,?_,?_⟩
    · obtain ⟨x,y,_,hy,he⟩ := hc
      exact (crosses_self X T).mpr ⟨y,hy,fun h => he (by simp [h])⟩
    · rintro ⟨U,V,hu,_,hv⟩
      exact hn ⟨U,V,hu,by simp,hv⟩
  rcases T.eq_empty_or_nonempty with rfl|ht
  · refine ⟨S,S,hs,hs,(crosses_empty X S).mp hc,?_⟩
    rintro ⟨U,V,hu,hv,_⟩
    exact hn ⟨U,V,hu,hv,by simp⟩
  exact ⟨S,T,hs,ht,hc,hn⟩

omit [DecidableEq τ] in
theorem common_miss (hf : ¬ GeneratedCross X k S T) (he : SmallEdge X k U V) :
    ∃ a b, ((a ∈ S ∧ b ∈ S) ∨ (a ∈ T ∧ b ∈ T)) ∧
      ¬ BelowRow X U a ∧ ¬ BelowRow X V b := by
  have aux : (∀ A ∈ ({U,V} : Set (Set τ)), ¬ ∀ i ∈ S, BelowRow X A i) ∨
      (∀ A ∈ ({U,V} : Set (Set τ)), ¬ ∀ i ∈ T, BelowRow X A i) := by
    by_contra! h
    obtain ⟨⟨A,ha,ha'⟩,⟨B,hb,hb'⟩⟩ := h
    exact hf ⟨A,B,he.clique A ha B hb,ha',hb'⟩
  rcases aux with h|h
  · push Not at h
    obtain ⟨a,ha,ha'⟩ := h U (by simp)
    obtain ⟨b,hb,hb'⟩ := h V (by simp)
    exact ⟨a,b,Or.inl ⟨ha,hb⟩,ha',hb'⟩
  · push Not at h
    obtain ⟨a,ha,ha'⟩ := h U (by simp)
    obtain ⟨b,hb,hb'⟩ := h V (by simp)
    exact ⟨a,b,Or.inr ⟨ha,hb⟩,ha',hb'⟩

theorem side_space_cross (hf : ¬ GeneratedCross X k S T) (he : SmallEdge X k U V)
    (hD : Dᴴ * D = sideGram S T) : SharpCross (SideSpace X D S T) U V := by
  obtain ⟨a,b,hab,ha,hb⟩ := common_miss hf he
  have hab' : a ∈ S ∪ T ∧ b ∈ S ∪ T := by
    rcases hab with h|h
    · exact ⟨Or.inl h.1,Or.inl h.2⟩
    · exact ⟨Or.inr h.1,Or.inr h.2⟩
  refine ⟨D.mulVecLin (Pi.single a 1),D.mulVecLin (Pi.single b 1),
    fun i hi => side_basis hab'.1 (fun h => ha ⟨i,hi,h⟩),
    fun i hi => side_basis hab'.2 (fun h => hb ⟨i,hi,h⟩),?_⟩
  rw [side_inner hD]
  simpa [Matrix.mulVec_single_one] using sideGram_on hab

theorem side_space_failure (hs : S.Nonempty) (ht : T.Nonempty)
    (hD : Dᴴ * D = sideGram S T) (hinj : Function.Injective D.mulVecLin) :
    ¬ SharpCross (SideSpace X D S T) S T := by
  rintro ⟨v,w,hv,hw,hn⟩
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  obtain ⟨x,rfl,hx⟩ := hv a ha
  obtain ⟨y,rfl,hy⟩ := hw b hb
  have hzero {U : Set τ} {z : τ → ℂ} (hz : ∀ i ∈ U, D.mulVecLin z ∈ SideSpace X D S T i)
      {i : τ} (hi : z i ≠ 0) : i ∉ U := by
    intro hu
    obtain ⟨z',he,h⟩ := hz i hu
    have := hinj he
    subst z'
    exact (h i hi).2 le_rfl
  apply hn
  rw [side_inner hD]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : y j = 0
  · simp [hj]
  have hd : i ≠ j := by
    rintro rfl
    exact (hx i hi).1.elim (hzero hv hi) (hzero hw hj)
  simp [sideGram_off (hzero hv hi) (hzero hw hj) hd]

end QuantumCommon
