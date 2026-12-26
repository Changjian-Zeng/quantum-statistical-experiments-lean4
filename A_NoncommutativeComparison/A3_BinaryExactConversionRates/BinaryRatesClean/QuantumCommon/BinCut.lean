import QuantumCommon.BinUniform

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  {A : Fin 2 → Sq H} {B : Fin 2 → Sq D}

theorem binUpper_cut {S T : Set ℝ} (hs : 0 ∈ S) (ht : 0 ∈ T)
    (h : ∀ r : ℝ, 0 ≤ r → ((∃ x ∈ S, r < x) ↔ ∃ x ∈ T, r < x)) :
    upperBounds S = upperBounds T := by
  ext a
  constructor
  · intro ha x hx
    by_contra! hl
    obtain ⟨y,hy,he⟩ := (h a (ha hs)).mpr ⟨x,hx,hl⟩
    exact he.not_ge (ha hy)
  · intro ha x hx
    by_contra! hl
    obtain ⟨y,hy,he⟩ := (h a (ha ht)).mp ⟨x,hx,hl⟩
    exact he.not_ge (ha hy)

/-- The upper cuts agree even when they have no finite endpoint. -/
theorem binFixed_upper (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ht : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    (ha : ∀ i, IsQuantumState (A i)) (hb : ∀ i, IsQuantumState (B i))
    (fa : (A 0).PosDef) (fb : (B 0).PosDef)
    (p : Exact X A) (u : Exact A X) (s : Exact Y B) (v : Exact B Y) :
    ∃ L : ℕ, upperBounds (eventualRates (plainBlocks X Y)) =
      upperBounds (binFixedSlopes A B L (binFlagCount 5 (binFailure X))) := by
  obtain ⟨L,hL,h⟩ := binFixed_uniform hx hy hs ht ha hb fa fb p u s v
  have st := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  refine ⟨L,?_⟩
  rw [← block_upper_eq st]
  exact binUpper_cut ⟨1,0,Nat.one_pos,st.empty 1,by simp⟩
    ⟨1,0,Nat.one_pos,hL 1 0 (st.empty 1),by simp⟩ h

/-- The two faithful compressed presentations exist even when both ambient
spaces have extra null directions. One choice works for all block sizes. -/
theorem binFixed_intrinsic (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin)
    (ht : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin) :
    ∃ (H D : Type) (_ : Fintype H) (_ : DecidableEq H) (_ : Fintype D) (_ : DecidableEq D)
      (A : Fin 2 → Sq H) (B : Fin 2 → Sq D) (L : ℕ),
      Exact X A ∧ Exact A X ∧ Exact Y B ∧ Exact B Y ∧
      (A 0).PosDef ∧ (B 0).PosDef ∧ (∀ i, IsQuantumState (A i)) ∧
      (∀ i, IsQuantumState (B i)) ∧
      upperBounds (eventualRates (plainBlocks X Y)) =
        upperBounds (binFixedSlopes A B L (binFlagCount 5 (binFailure X))) := by
  obtain ⟨H,f,d,A,fa,ha,p,u⟩ := frame_rebase_cut 0 hx (fun i => by
    apply domain_of_range (hx i).1 (hx 0).1
    fin_cases i
    · exact le_rfl
    · exact hs.le)
  obtain ⟨D,g,e,B,fb,hb,s,v⟩ := frame_rebase_cut 0 hy (fun i => by
    apply domain_of_range (hy i).1 (hy 0).1
    fin_cases i
    · exact le_rfl
    · exact ht)
  obtain ⟨L,hL⟩ := binFixed_upper hx hy hs ht ha hb fa fb p u s v
  exact ⟨H,D,f,d,g,e,A,B,L,p,u,s,v,fa,fb,ha,hb,hL⟩

end QuantumCommon
