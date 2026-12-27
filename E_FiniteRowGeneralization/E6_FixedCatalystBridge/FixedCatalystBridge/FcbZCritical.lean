import FcbTables

namespace FixedCatalystBridge
open QuantumCommon QCert BlockDiagMemory CriticalBlockStructure CatalyticStructure CatalystCenterPetz
open scoped Kronecker ENNReal

variable {T I D : Type} [Fintype T] [Nonempty T]
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

theorem three_class_critical [Nonempty D] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hr : 0 < asymptoticRateOf (plainBlocks X Y))
    (ht : asymptoticRateOf (plainBlocks X Y) ≠ ⊤) :
    asymptoticRateOf (preparedBlocks X Y) = asymptoticRateOf (plainBlocks X Y) ∧
    asymptoticRateOf (commonCatalyticBlocks X Y) = asymptoticRateOf (plainBlocks X Y) ∧
    (Attained (plainBlocks X Y) ↔
      (blockMonoid _ (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))).FG) ∧
    (Attained (plainBlocks X Y) ↔ PeriodData (plainBlocks X Y)) ∧
    (Attained (commonCatalyticBlocks X Y) ↔ (blockMonoid _ (common_stable hx hy)).FG) ∧
    (Attained (commonCatalyticBlocks X Y) ↔ PeriodData (commonCatalyticBlocks X Y)) ∧
    (Attained (preparedBlocks X Y) ↔ (blockMonoid _ (prepared_stable hx hy)).FG) ∧
    (Attained (preparedBlocks X Y) ↔ PeriodData (preparedBlocks X Y)) ∧
    (Attained (commonCatalyticBlocks X Y) → UniformCover X Y) ∧
    (Attained (preparedBlocks X Y) ↔
      ∃ (a b : ℕ) (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
        0 < a ∧ 0 < b ∧ asymptoticRateOf (plainBlocks X Y) = ENNReal.ofReal ((b:ℝ)/a) ∧
        (∀ i, IsQuantumState (L i)) ∧ Prepared X L ∧
        (∀ n m, preparedBlocks X Y n m ↔ a*m ≤ b*n) ∧
        (∀ n m, fixedBlocks X Y L n m ↔ a*m ≤ b*n)) := by
  obtain ⟨hc,fo,po,fc,pc,u⟩ := critical_blocks hx hy hr ht
  have eq := prepared_blocks_rate hx hy
  have st := prepared_stable hx hy
  have hp : 0 < asymptoticRateOf (preparedBlocks X Y) := eq.symm ▸ hr
  obtain ⟨fp,pp⟩ := prepared_structure hx hy hr ht
  refine ⟨eq,hc,fo,po,fc,pc,fp,pp,u,⟨fun ha => ?_,?_⟩⟩
  · obtain ⟨a,b,h⟩ := (attained_iff_peak st hp).mp ha
    obtain ⟨G,f,d,L,hl,pl,hf⟩ := prepared_peak_table hx hy h
    exact ⟨a,b,G,f,d,L,h.1,h.2.1,eq.symm.trans (peak_rate st h),hl,pl,
      fun n m => (hf n m).1,fun n m => (hf n m).2⟩
  rintro ⟨a,b,G,f,d,L,ha,_,he,_,_,h,_⟩
  exact ⟨a,b,ha,(h a b).mpr (Nat.mul_comm a b).le,eq.trans he⟩

end FixedCatalystBridge
