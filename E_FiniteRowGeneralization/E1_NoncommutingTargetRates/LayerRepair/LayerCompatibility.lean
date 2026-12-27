import LayerConstant

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal Classical

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y V U : ι → Sq J} {τ : Sq J} {j : ι}

def ApproachedByBlocks (X : ι → Sq I) (Y : ι → Sq J) (j : ι) : Prop :=
  ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m

theorem anchor_approach [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (p : 0 < anchorRate X Y j) : ApproachedByBlocks X Y j := by
  apply (trace_neighborhood Y _).mpr
  intro ε hε
  obtain ⟨Z,v⟩ := lt_iSup_iff.mp (p.trans_le (iInf_le _ (⟨ε,hε⟩ : Set.Ioi (0:ℝ))))
  have hz := Z.2.1.1
  rw [rate_eq_blocks (plain_stable X Z.val (fun i => (hx i).2) (fun i => (hz i).2)),
    lt_sSup_iff] at v
  obtain ⟨_,⟨_,⟨n,m,hn,g,rfl⟩,rfl⟩,e⟩ := v
  have hm : 0 < m := by
    by_contra! w
    simp [show m = 0 by omega] at e
  exact ⟨Z.val,⟨hz,Z.2.1.2,n,m,hn,hm,g⟩,Z.2.2⟩

theorem layer_compatibility (hx : ∀ i, IsQuantumState (X i))
    (p : ApproachedByBlocks X Y j) :
    (∀ i k, X i = X k → Y i = Y k) ∧ (∀ i, InsideRow X j i → InsideRow Y j i) := by
  constructor
  · intro i k e
    have cl : IsClosed {Z : ι → Sq J | Z i = Z k} :=
      isClosed_eq (continuous_apply i) (continuous_apply k)
    apply cl.mem_of_frequently_of_tendsto _ (continuous_id.tendsto Y)
    apply p.mono
    rintro Z ⟨hz,_,_,_,_,hm,g⟩
    exact plain_identical hx hz hm g e
  intro i h w hw
  obtain ⟨v,rfl⟩ := hw
  let F : (ι → Sq J) → J → ℂ := fun Z => (Z i).mulVecLin v
  have cf : Continuous F := by
    apply continuous_pi
    intro k
    simp only [F,mulVecLin_apply,mulVec,dotProduct]
    fun_prop
  apply (LinearMap.range (Y j).mulVecLin).isClosed_of_finiteDimensional.mem_of_frequently_of_tendsto
    _ (cf.tendsto Y)
  apply p.mono
  rintro Z ⟨hz,hj,_,_,_,hm,g⟩
  rw [← hj]
  exact layer_block_range hx hz hm g h ⟨v,rfl⟩

end QuantumCommon
