import QuantumCommon.IndexOrderSumFixed

/-! A finite experiment can be converted with a pairwise intersecting
auxiliary exactly when each two-row restriction admits its own such
conversion at the same word lengths. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 900000

variable {τ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem indexAllPairs_restrict (h : indexAllPairs X Y n m) (i j : τ) :
    sharedBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) n m := by
  rcases h with ⟨T,hT⟩ | ⟨K,f,d,D,hd,hs,T,hT⟩
  · apply ordinary_shared
    refine ⟨T,fun t => ?_⟩
    fin_cases t
    · exact hT i
    · exact hT j
  · refine ⟨K,f,d,D i,D j,hd i,hd j,hs i j,T,fun t => ?_⟩
    fin_cases t
    · exact hT i
    · exact hT j

/-- Extend a pair of auxiliary rows by zero outside its labels.
The intermediate rows are allowed to be subnormalized. -/
private theorem indexOrder_extend (i j : τ)
    (h : sharedBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) n m) :
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ k, (D k).PosSemidef) ∧ (D i).trace = 1 ∧ SharedRange (D i) (D j) ∧
      fixedBlocks X Y D n m := by
  classical
  obtain ⟨K,f,d,A,B,ha,hb,hs,T,hT⟩ := h
  let D := fun k => if k = i then A else if k = j then B else 0
  have hi : D i = A := by simp [D]
  refine ⟨K,f,d,D,?_,?_,?_,T,?_⟩
  · intro k
    unfold D
    split_ifs
    · exact ha.1
    · exact hb.1
    · exact PosSemidef.zero
  · rw [hi,ha.2]
  · rw [hi]
    by_cases he : j = i
    · rw [he,hi]
      obtain ⟨v,hv,hu,_⟩ := hs
      exact ⟨v,hv,hu,hu⟩
    · rw [show D j = B by simp [D,he]]
      exact hs
  · intro k
    change T.apply (tensorPowerMat (X k) n ⊗ₖ D k) = tensorPowerMat (Y k) m ⊗ₖ D k
    unfold D
    split_ifs with hk hj
    · subst k
      exact hT 0
    · subst k
      exact hT 1
    · simp
      exact map_zero T.toLinearMap

variable [Fintype τ]

theorem indexAllPairs_assemble
    (h : ∀ i j, sharedBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) n m) :
    indexAllPairs X Y n m := by
  classical
  choose K f d D hp ht hs hf using
    fun e : τ × τ => indexOrder_extend e.1 e.2 (h e.1 e.2)
  let : ∀ e, Fintype (K e) := f
  let : ∀ e, DecidableEq (K e) := d
  refine indexOrder_sum_all D hp (fun i => ⟨(i,i),?_⟩) (fun i j => ⟨(i,j),hs (i,j)⟩) hf
  exact (ht (i,i)).trans_ne one_ne_zero

theorem indexAllPairs_of_plain
    (h : ∀ i j, plainBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) n m) :
    indexAllPairs X Y n m :=
  indexAllPairs_assemble fun i j => ordinary_shared (h i j)

theorem indexAllPairs_iff :
    indexAllPairs X Y n m ↔
      ∀ i j, sharedBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) n m :=
  ⟨indexAllPairs_restrict,indexAllPairs_assemble⟩

end QuantumCommon
