import QuantumCommon.SignedUniversalExtract

/-! A criterion depending only on a fixed source, characterizing testing
against *every* finite-dimensional target. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {τ ι ο : Type} [Fintype τ] [Fintype ι] [Fintype ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {k : ℕ}

theorem local_tests_iff (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (hk : 2 ≤ k) :
    (∀ L : Set τ, L.ncard ≤ k → SupportTests (fun i : ↥L => X i) (fun i : ↥L => Y i)) ↔
    ((∀ i j, X i = X j → Y i = Y j) ∧
    (∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) ∧
    (∀ U V, SmallEdge X k U V → Crosses Y U V)) := by
  constructor
  · intro h
    have two (i j : τ) : SupportTests (fun r : ↥({i,j} : Set τ) => X r)
        (fun r : ↥({i,j} : Set τ) => Y r) := by
      apply h
      have hlt := Set.ncard_insert_le i ({j} : Set τ)
      rw [Set.ncard_singleton] at hlt
      omega
    refine ⟨fun i j => (two i j).1 ⟨i,by simp⟩ ⟨j,by simp⟩,
      fun i j => (two i j).2.1 ⟨i,by simp⟩ ⟨j,by simp⟩,?_⟩
    rintro U V ⟨hu,hc⟩
    let L := U ∪ V
    let e : ↥L → τ := Subtype.val
    have hs : e '' (e ⁻¹' U) = U :=
      Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inl hi⟩,rfl⟩)
    have ht : e '' (e ⁻¹' V) = V :=
      Set.image_preimage_eq_of_subset (fun i hi => ⟨⟨i,Or.inr hi⟩,rfl⟩)
    have hxy := (h L hu).2.2 (e ⁻¹' U) (e ⁻¹' V)
    have h1 := crosses_image X e (e ⁻¹' U) (e ⁻¹' V)
    have h2 := crosses_image Y e (e ⁻¹' U) (e ⁻¹' V)
    rw [hs,ht] at h1 h2
    exact h2.mp (hxy (h1.mpr hc))
  · rintro ⟨he,hm,hc⟩ L hl
    refine ⟨fun i j => he i j,fun i j => hm i j,?_⟩
    intro S T hs
    let e : ↥L → τ := Subtype.val
    apply (crosses_image Y e S T).mpr
    refine hc _ _ ⟨?_,(crosses_image X e S T).mp hs⟩
    refine (Set.ncard_le_ncard ?_).trans hl
    rintro _ (⟨i,_,rfl⟩|⟨i,_,rfl⟩) <;> exact i.property

theorem generates_local_tests (g : GeneratesCrossings X k) (hk : 2 ≤ k)
    (h : ∀ L : Set τ, L.ncard ≤ k →
      SupportTests (fun i : ↥L => X i) (fun i : ↥L => Y i)) : SupportTests X Y := by
  obtain ⟨he,hm,hc⟩ := (local_tests_iff X Y hk).mp h
  refine ⟨he,hm,?_⟩
  intro S T hx
  obtain ⟨U,V,hu,hs,ht⟩ := g S T hx
  obtain ⟨x,y,hx',hy',hn⟩ := hc U V hu
  refine ⟨x,y,?_,?_,hn⟩
  · intro i hi
    obtain ⟨j,hj,hle⟩ := hs i hi
    exact hm j i hle (hx' j hj)
  · intro i hi
    obtain ⟨j,hj,hle⟩ := ht i hi
    exact hm j i hle (hy' j hj)

variable [DecidableEq ι] [DecidableEq ο]

theorem local_prepared_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ↔
    (∀ L : Set τ, L.ncard ≤ k → SupportTests (fun i : ↥L => X i) (fun i : ↥L => Y i)) := by
  classical
  exact forall_congr' fun L => forall_congr' fun _ =>
    prepared_iff_tests (fun i : ↥L => hx i) (fun i : ↥L => hy i)

def UniversalSourceTest (X : τ → Matrix ι ι ℂ) (k : ℕ) : Prop :=
  ∀ {ο : Type} [Fintype ο] [DecidableEq ο] [Nonempty ο] (Y : τ → Matrix ο ο ℂ),
    (∀ i, IsQuantumState (Y i)) →
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) →
        Prepared X Y

/-- One finite physical experiment tests all missing consequences at once.
The auxiliary target dimension is at most 4 to the power of the label count. -/
theorem universal_edge_target (hx : ∀ i, IsQuantumState (X i)) (hk : 2 ≤ k) :
    ∃ Y : τ → Matrix (EdgeCoords τ) (EdgeCoords τ) ℂ,
      (∀ i, IsQuantumState (Y i)) ∧
      (∀ L : Set τ, L.ncard ≤ k → Prepared (fun i : ↥L => X i) (fun i : ↥L => Y i)) ∧
      (Prepared X Y ↔ GeneratesCrossings X k) := by
  classical
  let D := {W : Submodule ℂ (EdgeCoords τ → ℂ) // W ≠ ⊥}
  choose A ha ea using fun W : D => density_with_support W.val W.property
  let r : τ → D := fun i => ⟨EdgeSpace X k i,edge_space_nonzero hx (by omega) i⟩
  let Y := fun i => A (r i)
  have hy : ∀ i, IsQuantumState (Y i) := fun i => ha (r i)
  have ey : ∀ i, LinearMap.range (Y i).mulVecLin = EdgeSpace X k i := fun i => ea (r i)
  have hl : ∀ L : Set τ, L.ncard ≤ k →
      SupportTests (fun i : ↥L => X i) (fun i : ↥L => Y i) := by
    apply (local_tests_iff X Y hk).mpr
    refine ⟨?_,?_,?_⟩
    · intro i j he
      apply congrArg A
      apply Subtype.ext
      change EdgeSpace X k i = EdgeSpace X k j
      exact le_antisymm (edge_space_mono (by rw [he])) (edge_space_mono (by rw [he]))
    · intro i j h
      rw [ey,ey]
      exact edge_space_mono h
    · intro U V h
      exact (crosses_space ey U V).mpr (edge_space_cross h.generated)
  refine ⟨Y,hy,(local_prepared_iff hx hy).mpr hl,?_,fun g =>
    prepare_of_tests hx hy (generates_local_tests g hk hl)⟩
  intro hp S T h
  have hc := ((prepared_iff_tests hx hy).mp hp).2.2 S T h
  exact edge_space_extract ((crosses_space ey S T).mp hc) h

theorem universal_source_iff (hx : ∀ i, IsQuantumState (X i)) (hk : 2 ≤ k) :
    UniversalSourceTest X k ↔ GeneratesCrossings X k := by
  classical
  constructor
  · intro h
    obtain ⟨Y,hy,hl,he⟩ := universal_edge_target hx hk
    exact he.mp (h Y hy hl)
  · intro g ο _ _ _ Y hy hl
    exact prepare_of_tests hx hy (generates_local_tests g hk ((local_prepared_iff hx hy).mp hl))

end QuantumCommon
