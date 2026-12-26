import QuantumCommon.SignedUniversal

/-! With no two-row checks, universal testing is equivalent to perfect
distinguishability of the source. The empty experiment is included. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {k : ℕ}

def OrthogonalRows (X : τ → Matrix ι ι ℂ) : Prop :=
  ∀ i j, Crosses X {i} {j} → i = j

omit [Fintype τ] in
theorem OrthogonalRows.subsingleton (ho : OrthogonalRows X)
    {S T : Set τ} (h : Crosses X S T) : (S ∪ T).Subsingleton := by
  have hl : Crosses X S S := by
    obtain ⟨v,w,hv,_,hn⟩ := h
    exact (crosses_self X S).mpr ⟨v,hv,fun he => hn (by simp [he])⟩
  have hr : Crosses X T T := by
    obtain ⟨v,w,_,hw,hn⟩ := h
    exact (crosses_self X T).mpr ⟨w,hw,fun he => hn (by simp [he])⟩
  intro i hi j hj
  rcases hi with h1|h1 <;> rcases hj with h2|h2
  · exact ho i j (crosses_weaken hl (Set.singleton_subset_iff.mpr h1)
        (Set.singleton_subset_iff.mpr h2))
  · exact ho i j (crosses_weaken h (Set.singleton_subset_iff.mpr h1)
        (Set.singleton_subset_iff.mpr h2))
  · exact (ho j i (crosses_weaken h (Set.singleton_subset_iff.mpr h2)
        (Set.singleton_subset_iff.mpr h1))).symm
  · exact ho i j (crosses_weaken hr (Set.singleton_subset_iff.mpr h1)
        (Set.singleton_subset_iff.mpr h2))

variable [DecidableEq ι] [DecidableEq ο] [Nonempty ο]

theorem prepared_of_orthogonal (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ho : OrthogonalRows X) : Prepared X Y := by
  have hi (i j : τ) (h : LinearMap.range (X i).mulVecLin ≤
      LinearMap.range (X j).mulVecLin) : i = j := by
    obtain ⟨v,hv,hn⟩ := state_range_nonzero (hx i)
    apply ho
    exact ⟨v,v,by simpa [InCommon] using hv, by simpa [InCommon] using h hv,
      fun he => hn (dotProduct_star_self_eq_zero.mp he)⟩
  refine prepare_of_tests hx hy ⟨fun i j he => congrArg Y (hi i j (by rw [he])),
    fun i j hm => by rw [hi i j hm],?_⟩
  intro S T h
  refine crosses_weaken (A := S ∪ T) (B := S ∪ T) ?_ Set.subset_union_left Set.subset_union_right
  rw [crosses_self]
  rcases (S ∪ T).eq_empty_or_nonempty with he|⟨i,hi⟩
  · exact ⟨1,by simp [he,InCommon],one_ne_zero⟩
  obtain ⟨v,hv,hn⟩ := state_range_nonzero (hy i)
  refine ⟨v,?_,hn⟩
  intro j hj
  rw [ho.subsingleton h hj hi]
  exact hv

theorem local_prepared_unary (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : k ≤ 1) (L : Set τ) (hl : L.ncard ≤ k) :
    Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i) := by
  classical
  apply prepared_of_orthogonal (fun i : ↥L => hx i) (fun i : ↥L => hy i)
  intro i j _
  exact Subtype.ext ((Set.ncard_le_one_iff_subsingleton.mp (hl.trans hk)) i.property j.property)

/-- A single family of mutually orthogonal output states detects every
failure for no checks or for single-row checks. -/
theorem unary_edge_target (hx : ∀ i, IsQuantumState (X i)) (hk : k ≤ 1) :
    ∃ Y : τ → Matrix (EdgeCoords τ) (EdgeCoords τ) ℂ,
      (∀ i, IsQuantumState (Y i)) ∧
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ∧
      (Prepared X Y ↔ OrthogonalRows X) := by
  classical
  let e : τ → EdgeCoords τ := fun i => ({i},{i})
  have he : Function.Injective e := by
    intro i j h
    simpa [e] using h
  let W : τ → Submodule ℂ (EdgeCoords τ → ℂ) := fun i =>
    { carrier := {x | ∀ p, p ≠ e i → x p = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y h g p hp
        simp [h p hp,g p hp]
      smul_mem' := by
        intro a x h p hp
        simp [h p hp] }
  have hw (i : τ) : W i ≠ ⊥ := by
    have hm : Pi.single (e i) (1:ℂ) ∈ W i := by
      intro p hp
      exact Pi.single_eq_of_ne hp _
    intro heq
    rw [heq,Submodule.mem_bot] at hm
    simp at hm
  choose Y hy ey using fun i => density_with_support (W i) (hw i)
  refine ⟨Y,hy,local_prepared_unary hx hy hk,?_,prepared_of_orthogonal hx hy⟩
  intro hp i j hc
  obtain ⟨x,y,hx',hy',hn⟩ := (crosses_space ey _ _).mp
    (((prepared_iff_tests hx hy).mp hp).2.2 _ _ hc)
  by_contra h
  apply hn
  apply Finset.sum_eq_zero
  intro p _
  by_cases hi : p = e i
  · have hj : p ≠ e j := fun hh => h (he (hi.symm.trans hh))
    simp [hy' j rfl p hj]
  · simp [hx' i rfl p hi]

theorem universal_source_unary_iff (hx : ∀ i, IsQuantumState (X i)) (hk : k ≤ 1) :
    UniversalSourceTest X k ↔ OrthogonalRows X := by
  classical
  constructor
  · intro h
    obtain ⟨Y,hy,hl,he⟩ := unary_edge_target hx hk
    exact he.mp (h Y hy hl)
  · intro h ο _ _ _ Y hy _
    exact prepared_of_orthogonal hx hy h

def SourceCriterion (X : τ → Matrix ι ι ℂ) (k : ℕ) : Prop :=
  if k ≤ 1 then OrthogonalRows X else GeneratesCrossings X k

theorem universal_source_all_iff (hx : ∀ i, IsQuantumState (X i)) (k : ℕ) :
    UniversalSourceTest X k ↔ SourceCriterion X k := by
  unfold SourceCriterion
  split
  · exact universal_source_unary_iff hx (by assumption)
  · exact universal_source_iff hx (by omega)

theorem edge_target_all (hx : ∀ i, IsQuantumState (X i)) (k : ℕ) :
    ∃ Y : τ → Matrix (EdgeCoords τ) (EdgeCoords τ) ℂ,
      (∀ i, IsQuantumState (Y i)) ∧
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ∧
      (Prepared X Y ↔ SourceCriterion X k) := by
  unfold SourceCriterion
  by_cases hk : k ≤ 1
  · rw [ite_eq_left hk]
    exact unary_edge_target hx hk
  · rw [ite_eq_right hk]
    exact universal_edge_target hx (by omega)

end QuantumCommon
