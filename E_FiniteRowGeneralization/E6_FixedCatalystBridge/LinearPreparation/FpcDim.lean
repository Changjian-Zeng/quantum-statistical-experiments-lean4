import FixedCatalystBridge

namespace LinearPreparation
open Matrix QuantumCommon BlockDiagMemory QCert FixedCatalystBridge CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}

theorem direct_family_faithful (hx : ∀ i, IsFaithfulState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (ha : 0 < a) (b : ℕ) (i : T) :
    IsFaithfulState (directFamily X Y a b i) := by
  refine fiber_faithful (D := fun j : Fin a => Branch I D b j)
    (A := fun j => tensorPowerMat (X i) j.val ⊗ₖ tensorPowerMat (Y i) (reserve b j))
    ha (fun j => ⟨?_, ?_⟩)
  · exact (tensorPowerMat_posDef (hx i).1 j.val).kronecker
      (tensorPowerMat_posDef (hy i).1 (reserve b j))
  · exact (product_state (power_state (hx i).isQuantumState j.val)
      (power_state (hy i).isQuantumState (reserve b j))).2

theorem direct_family_card (I D : Type) [Fintype I] [Fintype D] (a b : ℕ) :
    Fintype.card (AuxSpace I D a b) =
      ∑ j : Fin a, Fintype.card I ^ j.val * Fintype.card D ^ (reserve b j) := by
  simp only [AuxSpace, Fintype.card_sigma, Branch, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]

variable [Nonempty T]

theorem compressed_direct_family (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (sx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (sy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (h : plainBlocks X Y a b) :
    ∃ (k l : ℕ) (Z : T → Sq (Fin k)) (W : T → Sq (Fin l)),
      (∀ i, k = (X i).rank) ∧ (∀ i, l = (Y i).rank) ∧
      (∀ i, IsFaithfulState (Z i)) ∧ (∀ i, IsFaithfulState (W i)) ∧
      Exact X Z ∧ Exact Z X ∧ Exact Y W ∧ Exact W Y ∧
      (∀ i, IsFaithfulState (directFamily Z W a b i)) ∧
      Exact (fun i => tensorPowerMat (X i) (2*a-1)) (fun i => directFamily Z W a b i) ∧
      ∀ n m : ℕ, a*m ≤ b*n → fixedBlocks X Y (fun i => directFamily Z W a b i) n m := by
  obtain ⟨k,Z,hz,xz,zx,_,hk,_⟩ := row_support_dimension hx sx
  obtain ⟨l,W,hw,yw,wy,_,hl,_⟩ := row_support_dimension hy sy
  have hzw : plainBlocks Z W a b :=
    exact_trans (exact_power zx a) (exact_trans h (exact_power yw b))
  have z := fun i => (hz i).isQuantumState
  have w := fun i => (hw i).isQuantumState
  refine ⟨k,l,Z,W,hk,hl,hz,hw,xz,zx,yw,wy,direct_family_faithful hz hw ha b,
    exact_trans (exact_power xz _) (fixed_catalyst_prepared z w ha hb hzw),?_⟩
  intro n m le
  have e := exact_id (fun i => directFamily Z W a b i)
  exact exact_trans (exact_kron (exact_power xz n) e)
    (exact_trans (fixed_catalyst_forward z w ha hb hzw n m le) (exact_kron (exact_power wy m) e))

theorem fixed_catalyst_dimension (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (sx : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin)
    (sy : ∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (h : plainBlocks X Y a b) :
    ∃ (d : ℕ) (L : T → Sq (Fin d)),
      0 < d ∧ (∀ i, d = ∑ j : Fin a,
        (X i).rank ^ j.val * (Y i).rank ^ (((a-1)*b)/a - (j.val*b)/a)) ∧
      (∀ i, IsFaithfulState (L i)) ∧ (∀ i, (L i).rank = d) ∧
      (∀ i j, LinearMap.range (L i).mulVecLin = LinearMap.range (L j).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) (2*a-1)) L ∧
      ∀ n m : ℕ, a*m ≤ b*n → fixedBlocks X Y L n m := by
  obtain ⟨k,l,Z,W,hk,hl,_,_,_,_,_,_,hf,hp,hbnd⟩ :=
    compressed_direct_family hx hy sx sy ha hb h
  obtain ⟨L,hL,lf,fl⟩ := reindex_register (L := fun i => directFamily Z W a b i) hf
  obtain ⟨t⟩ := ‹Nonempty T›
  refine ⟨_,L,Nat.pos_of_ne_zero (LieMemory.joint_dimension (hL t)).out,?_,hL,?_,
    register_shared hL,exact_trans hp fl,fun n m le => change_register lf fl (hbnd n m le)⟩
  · intro i
    rw [← hk i,← hl i]
    simpa only [Fintype.card_fin,reserve] using direct_family_card (Fin k) (Fin l) a b
  · intro i
    rw [rank_of_isUnit _ (hL i).1.isUnit,Fintype.card_fin]

end LinearPreparation
