import QuantumCommon.FcPowFinitePeriod

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

theorem fcAdjacent_bound {F : ℕ → ℕ → Prop} (hs : BlockStable F)
    {a k : ℕ} (h : F a a) (g : F (a+1) (a+1)) (hk : a*(a-1) ≤ k) : F k k :=
  fcLength_conductor (P := fun i => F i i) (hs.empty 0)
    (fun _ _ u v => hs.add u v) h g hk

theorem fcAdjacent_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    EventuallyFloor (plainBlocks X Y) 1 ↔
    ∃ a : ℕ, 0 < a ∧ plainBlocks X Y a a ∧ plainBlocks X Y (a+1) (a+1) := by
  simp only [EventuallyFloor,one_mul,Nat.floor_natCast]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+1,by omega,h _ (by omega),h _ (by omega)⟩
  · rintro ⟨a,_,h,g⟩
    exact ⟨a*(a-1),fun _ hk => fcAdjacent_bound
      (plain_stable _ _ (fun i => (hx i).2) (fun i => (hy i).2)) h g hk⟩

theorem fcDiagonal_period (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hp : ∃ n, 0 < n ∧ plainBlocks X Y n n) :
    ∃ d a : ℕ, 0 < d ∧ plainBlocks X Y (d*a) (d*a) ∧
      plainBlocks X Y (d*(a+1)) (d*(a+1)) ∧ (∀ k, plainBlocks X Y k k → d ∣ k) ∧
      ∀ k, d*(a*(a-1)) ≤ k → (plainBlocks X Y k k ↔ d ∣ k) := by
  have hs := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  exact fcLength_period (P := fun k => plainBlocks X Y k k) (hs.empty 0)
    (fun _ _ h g => hs.add h g) hp

theorem fcCritical_adjacent (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∃ t, FcAt X Y J t) :
    EventuallyFloor (plainBlocks (fcRows X (fcMass J (fcLimit X Y J))) Y) 1 ↔
    ∃ a : ℕ, 0 < a ∧ fcBlockCost X Y J a / a = fcLimit X Y J ∧
      fcBlockCost X Y J (a+1) / ((a+1 : ℕ) : ℝ) = fcLimit X Y J := by
  have hs := fcRows_state hx (fun i => (fcMass_pos J _ i).le)
    (fcMass_le J (fcLimit_spec hx hy hf).2.1)
  rw [fcAdjacent_iff hs hy]
  apply exists_congr
  intro a
  by_cases ha : 0 < a
  · rw [fcCritical_exact_iff hx hy hf ha,fcCritical_exact_iff hx hy hf (Nat.succ_pos a)]
  · simp [ha]

end QuantumCommon
