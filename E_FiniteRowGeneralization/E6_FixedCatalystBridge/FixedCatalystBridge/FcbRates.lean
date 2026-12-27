import FcbRestricted

namespace FixedCatalystBridge
open QuantumCommon QCert BlockDiagMemory CriticalBlockStructure CatalyticStructure CatalystCenterPetz
open scoped ENNReal

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}

def JointImage {G : Type} [Fintype G] (K : T → Sq G) : Prop :=
  ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin

def FloorRates (X : T → Sq I) (Y : T → Sq D) (P : Prop → Prop → Prop) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ P (Prepared X K) (JointImage K) ∧
    ∀ n : ℕ, 0 < n → fixedBlocks X Y K n ⌊r * n⌋₊}

theorem slope_floor {a : ℕ} (ha : 0 < a) (b n : ℕ) :
    a * ⌊(b:ℝ)/a * n⌋₊ ≤ b*n := by
  have h := Nat.floor_le (by positivity : 0 ≤ (b:ℝ)/a*n)
  rw [div_mul_eq_mul_div] at h ⊢
  rw [le_div_iff₀ (by positivity),mul_comm _ (a:ℝ)] at h
  exact_mod_cast h

theorem slope_zero_register (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {P : Prop → Prop → Prop}
    (ok : ∀ A B, A → B → P A B) : 0 ∈ FloorRates X Y P := by
  let K := fun i => tensorPowerMat (X i) 0
  refine ⟨le_rfl,_,inferInstance,inferInstance,K,
    fun i => tensorPowerMat_isQuantumState (hx i) 0,ok _ _ ?_ ?_,?_⟩
  · exact ⟨1,one_pos,discard_power X (fun i => (hx i).2) (Nat.zero_le 1)⟩
  · intro i j
    have e : K i = K j := by ext; simp [K,tensorPowerMat_apply]
    rw [e]
  intro n _
  simpa using (fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)).empty n

theorem floor_sup_of_slopes (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {P : Prop → Prop → Prop}
    (incl : blockSlopes (plainBlocks X Y) ⊆ FloorRates X Y P)
    (bound : ∀ {G : Type} [Fintype G] [DecidableEq G] {K : T → Sq G},
      (∀ i, IsQuantumState (K i)) → P (Prepared X K) (JointImage K) →
      upperBounds (blockSlopes (plainBlocks X Y)) ⊆ upperBounds (blockSlopes (fixedBlocks X Y K))) :
    asymptoticRateOf (plainBlocks X Y) = sSup (ENNReal.ofReal '' FloorRates X Y P) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  apply ofReal_sup_eq_of_upper_eq
  refine Set.Subset.antisymm ?_ (upperBounds_mono_set incl)
  rintro r hr s ⟨_,G,_,_,K,hk,hp,hf⟩
  exact eventual_le_block_bound (bound (K := K) hk hp hr) ⟨1,hf⟩

theorem prepared_sup_condition (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {P : Prop → Prop → Prop}
    (incl : blockSlopes (plainBlocks X Y) ⊆ FloorRates X Y P)
    (need : ∀ A B, P A B → A) :
    asymptoticRateOf (plainBlocks X Y) = sSup (ENNReal.ofReal '' FloorRates X Y P) := by
  apply floor_sup_of_slopes hx hy incl
  rintro G _ _ K hk hp r hr _ ⟨n,m,hn,f,rfl⟩
  exact prepared_bound hx hy hr ⟨n,m,hn,⟨G,_,_,K,hk,need _ _ hp,f⟩,rfl⟩

theorem common_sup_condition [Fintype T] [Nonempty T] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {P : Prop → Prop → Prop}
    (incl : blockSlopes (plainBlocks X Y) ⊆ FloorRates X Y P)
    (need : ∀ A B, P A B → B) :
    asymptoticRateOf (plainBlocks X Y) = sSup (ENNReal.ofReal '' FloorRates X Y P) := by
  apply floor_sup_of_slopes hx hy incl
  rintro G _ _ K hk hp r hr _ ⟨n,m,hn,f,rfl⟩
  rw [← common_upper_bounds hx hy] at hr
  exact hr ⟨n,m,hn,⟨G,_,_,K,hk,need _ _ hp,f⟩,rfl⟩

end FixedCatalystBridge
