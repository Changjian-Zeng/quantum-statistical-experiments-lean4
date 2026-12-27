import OrbitComparison

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y Z U : ι → Sq J}

def RowRepair (X : ι → Sq I) (Z U : ι → Sq J) (l t : ℕ) : Prop :=
  Exact (fun i => tensorPowerMat (Z i) l ⊗ₖ tensorPowerMat (X i) t)
    (fun i => tensorPowerMat (U i) (l+t+1))

theorem row_repair_block (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) {n m l t : ℕ} (p : plainBlocks X Z n m)
    (g : RowRepair X Z U l t) :
    plainBlocks X U (n*l+m*t) (m*(l+t+1)) := by
  have h := repeat_block (plain_stable X Z (fun i => (hx i).2) (fun i => (hz i).2)) p l
  apply exact_trans (keep_suffix h)
  obtain ⟨F,f⟩ := exact_power g m
  refine ⟨relabel (pairedWords J I m l t) (flatWord J m (l+t+1)) F,fun i => ?_⟩
  dsimp only at f ⊢
  rw [paired_words_power,relabel_apply,f,tensor_flatten]

/-- A local channel condition. The neighborhood can depend on U and the
two lengths. Only nearby rows obtainable in some positive block are tested. -/
def LocalRepair (X : ι → Sq I) (Y : ι → Sq J) (j : ι) (U : ι → Sq J) : Prop :=
  ∃ (l t : ℕ), 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ Z : ι → Sq J, (∀ i, IsQuantumState (Z i)) → Z j = Y j →
    (∀ i, halfTrace (Z i - Y i) < δ) →
    (∃ n m : ℕ, 0 < n ∧ 0 < m ∧ plainBlocks X Z n m) → RowRepair X Z U l t

theorem anchor_repair_gain (hx : ∀ i, IsQuantumState (X i)) {j : ι}
    (h : 1 ≤ anchorRate X Y j) (g : LocalRepair X Y j U) : StrictGain X U := by
  obtain ⟨l,t,hl,δ,hδ,f⟩ := g
  let r := (l:ℝ)/((l:ℝ)+1)
  have h1 : ENNReal.ofReal r < 1 :=
    ENNReal.ofReal_lt_one.mpr ((div_lt_one (by positivity)).mpr (lt_add_one _))
  obtain ⟨Z,v⟩ := lt_iSup_iff.mp
    (h1.trans_le (h.trans (iInf_le _ (⟨δ,hδ⟩ : Set.Ioi (0:ℝ)))))
  have hz := Z.2.1.1
  rw [rate_eq_blocks (plain_stable X Z.val (fun i => (hx i).2) (fun i => (hz i).2)),
    lt_sSup_iff] at v
  obtain ⟨_,⟨_,⟨n,m,hn,p,rfl⟩,rfl⟩,e⟩ := v
  have q : r < (m:ℝ)/n := lt_of_not_ge fun w => e.not_ge (ENNReal.ofReal_le_ofReal w)
  have gap : n*l + m*t < m*(l+t+1) := StateMixtures.strict_repair hn rfl q
  have hm : 0 < m := by
    by_contra! he
    simp [show m = 0 by omega] at gap
  have k := f Z hz Z.2.1.2 Z.2.2 ⟨n,m,hn,hm,p⟩
  exact ⟨_,_,Nat.add_pos_left (Nat.mul_pos hn hl) _,gap,row_repair_block hx hz p k⟩

variable {a b h : ℕ} {A : Fin h → Sq (Fin a)} {B : Fin h → Sq (Fin b)}

theorem anchor_le_of_near (ha : ∀ i, IsQuantumState (A i)) {j : Fin h}
    (g : NearbyBlocks B j (AtLeastOne A)) : 1 ≤ anchorRate A B j := by
  apply le_iInf
  intro ε
  obtain ⟨Z,⟨hz,hj,p⟩,v⟩ := g ε ε.2
  exact le_iSup_of_le ⟨Z,⟨hz,hj⟩,v⟩ ((threshold_rate_one ha hz).mp p)

theorem anchor_consecutive (ha : ∀ i, IsQuantumState (A i)) (j : Fin h) :
    NearbyBlocks B j (EqualBlocks A) ↔ NearbyBlocks B j (fun Z =>
      ∃ n, 0 < n ∧ reducedBlocks A Z n n ∧ reducedBlocks A Z (n+1) (n+1)) := by
  have e (Z : Fin h → Sq (Fin b)) (hz : ∀ i, IsQuantumState (Z i)) :
      EqualBlocks A Z ↔ ∃ n, 0 < n ∧ reducedBlocks A Z n n ∧ reducedBlocks A Z (n+1) (n+1) := by
    rw [← reduced_relation A Z,← plain_one_iff_consecutive ha hz]
    simp [EqualBlocks,EventuallyFloor,eventually_atTop]
  constructor
  · intro p ε hε
    obtain ⟨Z,⟨hz,hj,g⟩,v⟩ := p ε hε
    exact ⟨Z,⟨hz,hj,(e Z hz).mp g⟩,v⟩
  intro p ε hε
  obtain ⟨Z,⟨hz,hj,g⟩,v⟩ := p ε hε
  exact ⟨Z,⟨hz,hj,(e Z hz).mpr g⟩,v⟩

end QuantumCommon
