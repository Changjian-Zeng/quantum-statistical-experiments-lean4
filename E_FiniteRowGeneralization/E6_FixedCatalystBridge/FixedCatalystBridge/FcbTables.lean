import FcbFloor
import FcbZRates

namespace FixedCatalystBridge
open Matrix QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open CatalystCenterPetz
open scoped ENNReal Kronecker

variable {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype T] [Nonempty T] {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}

theorem prepared_stable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    BlockStable (preparedBlocks X Y) := by
  have tx (i) := (hx i).2
  have ty (i) := (hy i).2
  constructor
  · intro n
    have h := block_class_inclusions hx hy
    exact h.2 n 0 (h.1 n 0 ((plain_stable X Y tx ty).empty n))
  · rintro n m r s ⟨G,_,_,K,hk,⟨c,hc,g⟩,u⟩ ⟨H,_,_,L,hl,⟨d,hd,h⟩,v⟩
    refine ⟨G × H,inferInstance,inferInstance,fun i => K i ⊗ₖ L i,
      fun i => product_state (hk i) (hl i),
      ⟨c+d,by omega,exact_trans (powers_pair X c d).1 (exact_kron g h)⟩,?_⟩
    exact (fixed_stable X Y _ tx ty).add (arcSlackShift_aux u L) (fixed_second v K)
  rintro n m k ⟨G,f,d,K,hk,hp,h⟩ hl
  exact ⟨G,f,d,K,hk,hp,(fixed_stable X Y K tx ty).down h hl⟩

theorem prepared_structure (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < asymptoticRateOf (plainBlocks X Y)) (ht : asymptoticRateOf (plainBlocks X Y) ≠ ⊤) :
    (Attained (preparedBlocks X Y) ↔
      (blockMonoid _ (prepared_stable hx hy)).FG) ∧
    (Attained (preparedBlocks X Y) ↔ PeriodData (preparedBlocks X Y)) := by
  rw [← prepared_blocks_rate hx hy] at hr ht
  exact ⟨attained_iff_fg (prepared_stable hx hy) hr ht,
    attained_iff_period (prepared_stable hx hy) hr⟩

omit [Fintype T] [Nonempty T] in
theorem prepared_peak_table (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : Peak (preparedBlocks X Y) a b) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
      (∀ i, IsQuantumState (L i)) ∧ Prepared X L ∧ ∀ n m,
        (preparedBlocks X Y n m ↔ a*m ≤ b*n) ∧ (fixedBlocks X Y L n m ↔ a*m ≤ b*n) := by
  obtain ⟨G,f,d,L,hl,pl,h⟩ := prepared_all_lengths hx hy hp.1 hp.2.1 hp.2.2.1
  exact ⟨G,f,d,L,hl,pl,fun n m =>
    ⟨⟨hp.2.2.2 n m,fun e => ⟨G,f,d,L,hl,pl,h n m e⟩⟩,
      ⟨fun e => hp.2.2.2 n m ⟨G,f,d,L,hl,pl,e⟩,h n m⟩⟩⟩

theorem restricted_with_idle {J : Type*} [Nonempty J] {B : J → Type}
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : Peak (plainBlocks X Y) a b) (A : ∀ j, T → Sq (B j)) (ok : ∀ j, Allowed X (A j)) :
    ∃ U : Finset J, U.card ≤ max 1 (sylvester a b) ∧ ∀ n m,
      (∃ j, fixedBlocks X Y (A j) n m) ↔ ∃ j ∈ U, fixedBlocks X Y (A j) n m := by
  classical
  obtain ⟨U,hu,h⟩ := restricted_catalyst_finite_cover hx hy hp A ok
  have haveSet : ∃ V : Finset J, U ⊆ V ∧ V.Nonempty ∧ V.card ≤ max 1 (sylvester a b) := by
    rcases U.eq_empty_or_nonempty with e|hn
    · subst U
      exact ⟨{Classical.arbitrary J},Finset.empty_subset _,Finset.singleton_nonempty _,
        by simp⟩
    exact ⟨U,Finset.Subset.refl _,hn,hu.trans (le_max_right _ _)⟩
  obtain ⟨V,sub,⟨i,hi⟩,hv⟩ := haveSet
  refine ⟨V,hv,fun n m => ⟨fun hf => ?_,fun ⟨j,_,hj⟩ => ⟨j,hj⟩⟩⟩
  rcases (h n m).mp hf with g|⟨j,hj,g⟩
  · exact ⟨i,hi,exact_kron g (exact_id (A i))⟩
  exact ⟨j,sub hj,g⟩

end FixedCatalystBridge
