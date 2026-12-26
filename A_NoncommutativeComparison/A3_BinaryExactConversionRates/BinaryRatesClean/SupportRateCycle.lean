import SupportRateTests
import WeakPath
import QuantumCommon.OrderCycleGrid

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {ρ σ : Sq G}

theorem cycle_equal (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {n : ℕ} (hn : 0 < n) (p : plainBlocks X Y n n) : overlapBlocks X Y 1 1 := by
  by_cases h : X 0 * X 1 = 0
  · exact overlap_contains_shared (ordinary_shared (orthogonal_blocks hx hy h 1 1 one_pos))
  have k : Y 0 * Y 1 ≠ 0 := ((pair_tests_iff hx hy).mp (support_blocks hx hy p hn)).2.2.1 h
  exact cycle_block hx hy h k hn (by simpa only [Nat.mul_one] using p)

theorem weak_cycle_one (hx : ∀ i, IsQuantumState (X i)) (hs : IsQuantumState σ)
    (p : PreWeak ρ σ (fun Y => ∃ n : ℕ, 0 < n ∧ plainBlocks X Y n n)) :
    PreWeak ρ σ (fun Y => overlapBlocks X Y 1 1) := by
  intro U hu
  obtain ⟨A, hA, ha, n, hn, t⟩ := p U hu
  refine ⟨A, hA, ha, cycle_equal hx ?_ hn t⟩
  intro i
  fin_cases i
  · exact ha
  · exact hs

theorem weak_cycle (hx : ∀ i, IsQuantumState (X i)) (hs : IsQuantumState σ)
    (p : PreWeak ρ σ (fun Y => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → plainBlocks X Y n n)) :
    PreWeak ρ σ (fun Y => overlapBlocks X Y 1 1) := by
  apply weak_cycle_one hx hs
  intro U hu
  obtain ⟨A, hA, ha, N, t⟩ := p U hu
  exact ⟨A, hA, ha, N+1, Nat.succ_pos _, t _ (Nat.le_succ N)⟩

theorem weak_cycle_floor (hx : ∀ i, IsQuantumState (X i)) (hs : IsQuantumState σ)
    (p : PreWeak ρ σ (fun Y => EventuallyFloor (plainBlocks X Y) 1)) :
    PreWeak ρ σ (fun Y => overlapBlocks X Y 1 1) := by
  apply weak_cycle hx hs
  intro U hu
  obtain ⟨A, hA, ha, N, t⟩ := p U hu
  exact ⟨A, hA, ha, N, fun n hn => by simpa using t n hn⟩

end ArcRates
#print axioms ArcRates.cycle_equal
#print axioms ArcRates.weak_cycle_one
#print axioms ArcRates.weak_cycle
#print axioms ArcRates.weak_cycle_floor
