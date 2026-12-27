import FcbBase
import FcbCover

namespace FixedCatalystBridge
open Finset QuantumCommon QCert BlockDiagMemory CriticalBlockStructure CatalyticStructure
open CatalystCenterPetz
open scoped ENNReal

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}

theorem bounded_peak {F : ℕ → ℕ → Prop} (ha : 0 < a)
    (h : ∀ n m, F n m → a*m ≤ b*n) : (b:ℝ)/a ∈ upperBounds (blockSlopes F) := by
  rintro _ ⟨n,m,hn,hf,rfl⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (m:ℝ)]
  exact_mod_cast h n m hf

theorem stable_tiles {S : ℕ → ℕ → Prop} (hs : BlockStable S) (hp : Peak S a b) :
    TileRules S a b := by
  refine ⟨hs.empty,hp.2.2.1,hp.2.2.2,?_,fun h => hs.add h hp.2.2.1,fun h => hs.down h⟩
  intro n m h
  exact hs.add h (hs.empty 1)

variable {G : Type} [Fintype G] [DecidableEq G] {K : T → Sq G}

def Allowed (X : T → Sq I) (K : T → Sq G) : Prop :=
  (∀ i, IsQuantumState (K i)) ∧ (Prepared X K ∨
    ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)

theorem prepared_bound (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ} (hr : r ∈ upperBounds (blockSlopes (plainBlocks X Y))) :
    r ∈ upperBounds (blockSlopes (preparedBlocks X Y)) := by
  rintro _ ⟨n,m,hn,⟨G,_,_,K,hk,hp,h⟩,rfl⟩
  rcases Nat.eq_zero_or_pos m with e|hm
  · subst m
    exact hr ⟨n,0,hn,(plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)).empty n,rfl⟩
  exact prepared_power_bound hx hy hk hn hm (prepared_source_power hx hn hp) h r hr

variable [Fintype T] [Nonempty T]

theorem allowed_peak (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : Peak (plainBlocks X Y) a b) (hk : Allowed X K) : Peak (fixedBlocks X Y K) a b := by
  have st := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
  have ub := bounded_peak hp.1 hp.2.2.2
  have hu : (b:ℝ)/a ∈ upperBounds (blockSlopes (fixedBlocks X Y K)) := by
    rintro _ ⟨n,m,hn,h,rfl⟩
    rcases hk.2 with hg|hg
    · exact prepared_bound hx hy ub ⟨n,m,hn,⟨G,_,_,K,hk.1,hg,h⟩,rfl⟩
    rw [← common_upper_bounds hx hy] at ub
    exact ub ⟨n,m,hn,⟨G,_,_,K,hk.1,hg,h⟩,rfl⟩
  have hf : fixedBlocks X Y K a b := exact_kron hp.2.2.1 (exact_id K)
  have e : asymptoticRateOf (fixedBlocks X Y K) = ENNReal.ofReal ((b:ℝ)/a) := by
    refine le_antisymm ?_ (slope_le st hp.1 hf)
    rw [rate_eq_blocks st]
    apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hu hr)
  exact peak_of_rate st (by rw [e]; exact ENNReal.ofReal_pos.mpr (div_pos (Nat.cast_pos.mpr hp.2.1) (Nat.cast_pos.mpr hp.1))) hp.1 hf e

theorem restricted_catalyst_finite_cover {J : Type*} [Nonempty J] {B : J → Type}
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : Peak (plainBlocks X Y) a b) (A : ∀ j, T → Sq (B j)) (ok : ∀ j, Allowed X (A j)) :
    ∃ U : Finset J, U.card ≤ sylvester a b ∧ ∀ n m,
      (∃ j, fixedBlocks X Y (A j) n m) ↔
      plainBlocks X Y n m ∨ ∃ j ∈ U, fixedBlocks X Y (A j) n m := by
  classical
  let F := fun j => fixedBlocks X Y (A j)
  let S := fun n m => ∃ j, F j n m
  let z := Classical.arbitrary J
  have st (j) := fixed_stable X Y (A j) (fun i => (hx i).2) (fun i => (hy i).2)
  have ht (j) : TileRules (F j) a b := stable_tiles (st j) (allowed_peak hx hy hp (ok j))
  have hs : TileRules S a b := by
    refine ⟨fun n => ⟨z,(ht z).empty n⟩,⟨z,(ht z).vertex⟩,?_,?_,?_,?_⟩
    · rintro n m ⟨j,h⟩; exact (ht j).slope _ _ h
    · rintro n m ⟨j,h⟩; exact ⟨j,(ht j).pad h⟩
    · rintro n m ⟨j,h⟩; exact ⟨j,(ht j).shift h⟩
    · rintro n m k ⟨j,h⟩ hk; exact ⟨j,(ht j).down h hk⟩
  obtain ⟨E,he,_,hw,all⟩ := sylvester_cover_bound hp.1 hp.2.1 hs
  let pick (w : ↥E) := Classical.choose (hw w w.property)
  refine ⟨E.attach.image pick,card_image_le.trans (by rw [card_attach]; exact he),fun n m => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨w,hw',k,u,e,g⟩ := (all n m).mp h
    rcases mem_union.mp hw' with hse | hE
    · left
      have t := stable_tiles (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)) hp
      exact spread_feasible (S := plainBlocks X Y) t.pad t.shift
        (fun _ l => seed_feasible (t.empty 0) (fun _ hr => t.down t.vertex hr.le) l)
        ⟨w,hse,k,u,e,g⟩
    let y : ↥E := ⟨w,hE⟩
    have hv : F (pick y) w.1 w.2 := Classical.choose_spec (hw w hE)
    refine Or.inr ⟨pick y,mem_image.mpr ⟨y,mem_attach _ _,rfl⟩,?_⟩
    exact spread_feasible (S := F (pick y)) (E := {w}) (ht _).pad (ht _).shift
      (fun v h' => (mem_singleton.mp h').symm ▸ hv) ⟨w,mem_singleton_self _,k,u,e,g⟩
  rintro (h|⟨j,_,h⟩)
  · exact ⟨z,exact_kron h (exact_id (A z))⟩
  exact ⟨j,h⟩

end FixedCatalystBridge
