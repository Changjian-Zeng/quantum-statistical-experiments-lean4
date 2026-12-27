import CbsAux
import CbsFloor

namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory CatalyticStructure QCert

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {p q : ℕ}

/-- One finite common support family, chosen before the block property. -/
def SingleFamily (X : T → Sq I) (Y : T → Sq D) (H : (ℕ → ℕ → Prop) → Prop) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    H (fixedBlocks X Y K)

theorem tests_one (h : TwoTests (commonCatalyticBlocks X Y) p q) :
    SingleFamily X Y (fun H => TwoTests H p q) := by
  obtain ⟨⟨k,hk,ha,hb⟩,u,v,hu,hv,hf,he⟩ := h
  let L : Finset (ℕ × ℕ) := {(k*q,k*p), ((k+1)*q,(k+1)*p), (u,v)}
  have hL : ∀ x ∈ L, commonCatalyticBlocks X Y x.1 x.2 := by
    intro x hx
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hf
  obtain ⟨G,_,_,K,hs,hr,hw⟩ := finite_common L hL
  exact ⟨G,inferInstance,inferInstance,K,hs,hr,
    ⟨k,hk,hw (k*q,k*p) (by simp [L]),hw ((k+1)*q,(k+1)*p) (by simp [L])⟩,
    u,v,hu,hv,hw (u,v) (by simp [L]),he⟩

theorem one_floor_common {r : ℝ} (hw : SingleFamily X Y (fun H => EventuallyFloor H r)) :
    EventuallyFloor (commonCatalyticBlocks X Y) r := by
  obtain ⟨G,_,_,K,hk,hs,N,hN⟩ := hw
  exact ⟨N,fun n hn => ⟨G,inferInstance,inferInstance,K,hk,hs,hN n hn⟩⟩

theorem tests_one_floor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hq : 0 < q) (hc : Nat.Coprime p q) (ht : SingleFamily X Y (fun H => TwoTests H p q)) :
    SingleFamily X Y (fun H => EventuallyFloor H ((p:ℝ) / q)) := by
  obtain ⟨G,_,_,K,hk,hs,hw⟩ := ht
  exact ⟨G,inferInstance,inferInstance,K,hk,hs,
    floor_of_tests (fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)) hq hc hw⟩

/-- One family handles all sufficiently large lengths, even if the
original quantifier allowed a different family for each length. -/
theorem catalytic_floor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    (EventuallyFloor (commonCatalyticBlocks X Y) ((p:ℝ) / q) ↔
      TwoTests (commonCatalyticBlocks X Y) p q) ∧
    (TwoTests (commonCatalyticBlocks X Y) p q ↔ SingleFamily X Y (fun H => TwoTests H p q)) ∧
    (EventuallyFloor (commonCatalyticBlocks X Y) ((p:ℝ) / q) ↔
      SingleFamily X Y (fun H => EventuallyFloor H ((p:ℝ) / q))) := by
  have h := floor_iff_tests (common_stable hx hy) hp hq hc
  have step := tests_one_floor hx hy hq hc
  exact ⟨h, ⟨tests_one, fun t => h.mp (one_floor_common (step t))⟩,
    ⟨fun t => step (tests_one (h.mp t)),one_floor_common⟩⟩

theorem ordinary_floor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    EventuallyFloor (plainBlocks X Y) ((p:ℝ) / q) ↔ TwoTests (plainBlocks X Y) p q :=
  floor_iff_tests (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)) hp hq hc

end CriticalBlockStructure
