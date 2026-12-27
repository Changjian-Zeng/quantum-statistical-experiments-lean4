import CbsPeriodBasic
import CbsGenStep

/-! Critical blocks and the maximum feasible value in each row. -/
namespace CriticalBlockStructure
open QuantumCommon
variable {F : ℕ → ℕ → Prop} {p q k j n m : ℕ} {f : ℕ → ℕ}

theorem ray_bound (hp : Peak F (q*k) (p*k)) (h : F n m) : q*m ≤ p*n := by
  have hk := Nat.pos_of_mul_pos_left hp.1
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [Nat.mul_right_comm q m, Nat.mul_right_comm p n]
  exact hp.2.2.2 n m h

theorem max_rows (hs : BlockStable F) (hp : Peak F (q*k) (p*k)) :
    ∃ f : ℕ → ℕ, ∀ n m, F n m ↔ m ≤ f n := by
  classical
  have hq := Nat.pos_of_mul_pos_right hp.1
  refine ⟨fun n => Nat.findGreatest (F n) (p*n), fun n m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · exact Nat.le_findGreatest ((Nat.le_mul_of_pos_left m hq).trans (ray_bound hp hm)) hm
  · exact hs.down (Nat.findGreatest_spec (Nat.zero_le (p*n)) (hs.empty n)) hm

theorem index_zero (hp : Peak F (q*k) (p*k)) (hf : ∀ n m, F n m ↔ m ≤ f n) :
    F (q*j) (p*j) ↔ Deficit p q f (q*j) = 0 := by
  rw [hf, Deficit, Nat.sub_eq_zero_iff_le, Nat.mul_left_comm]
  exact ⟨Nat.mul_le_mul_left _, fun h => Nat.le_of_mul_le_mul_left h
    (Nat.pos_of_mul_pos_right hp.1)⟩

theorem zero_divisible (hp : Peak F (q*k) (p*k)) (hc : Nat.Coprime p q)
    (hf : ∀ n m, F n m ↔ m ≤ f n) (hz : Deficit p q f n = 0) : q ∣ n := by
  apply hc.symm.dvd_of_dvd_mul_left
  exact ⟨f n, le_antisymm (Nat.sub_eq_zero_iff_le.mp hz)
    (ray_bound hp ((hf _ _).mpr le_rfl))⟩

theorem critical_decline (hs : BlockStable F) (hf : ∀ n m, F n m ↔ m ≤ f n)
    (hj : F (q*j) (p*j)) (n : ℕ) : Deficit p q f (n+q*j) ≤ Deficit p q f n := by
  have he := (hf _ _).mp (hs.add ((hf n _).mpr le_rfl) hj)
  have hm := Nat.mul_le_mul_left q he
  rw [Nat.mul_add, Nat.mul_left_comm q p] at hm
  unfold Deficit
  rw [Nat.mul_add]
  omega

theorem critical_period (hs : BlockStable F) (hp : Peak F (q*k) (p*k))
    (hf : ∀ n m, F n m ↔ m ≤ f n) (hj : F (q*j) (p*j)) :
    TailPeriod (Deficit p q f) (q*j) := by
  by_cases he : j = 0
  · exact ⟨0, fun n _ => by simp [he]⟩
  have hq := Nat.pos_of_mul_pos_right hp.1
  have hpos := Nat.pos_of_mul_pos_right hp.2.1
  have hstep : Peak F (q*j) (p*j) := by
    refine ⟨Nat.mul_pos hq (Nat.pos_of_ne_zero he), Nat.mul_pos hpos (Nat.pos_of_ne_zero he),
      hj, fun n m h => ?_⟩
    rw [Nat.mul_right_comm q j, Nat.mul_right_comm p j]
    exact Nat.mul_le_mul_right j (ray_bound hp h)
  obtain ⟨N, hN⟩ := peak_step hs hstep
  refine ⟨N, fun n hn => le_antisymm (critical_decline hs hf hj n) ?_⟩
  have hle : f (n+q*j) ≤ f n + p*j := by
    rcases hN n _ hn ((hf _ _).mpr le_rfl) with h | h
    · omega
    · have := (hf _ _).mp h
      omega
  have hm := Nat.mul_le_mul_left q hle
  rw [Nat.mul_add, Nat.mul_left_comm q p] at hm
  unfold Deficit
  rw [Nat.mul_add]
  omega

end CriticalBlockStructure
