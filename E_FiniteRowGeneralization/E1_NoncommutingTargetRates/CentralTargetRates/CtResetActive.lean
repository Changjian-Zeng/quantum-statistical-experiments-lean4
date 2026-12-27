import CtResetMix

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

open scoped Classical
scoped notation "SlotLive" => (fun {τ K L : Type} [Fintype K]
    (Y : τ → Sq K) (B : L → Sq K) (i : τ) (a : L) =>
  ite (B a * Y i = 0) (0:ℝ) 1)

scoped notation "SlotTotal" => (fun {τ K L : Type} [Fintype K] [Fintype L]
    (Y : τ → Sq K) (B : L → Sq K) (ε : ℝ) (i : τ) =>
  ∑ a, SlotLive Y B i a * SlotWeight Y B ε i a)

scoped notation "SlotProb" => (fun {τ K L : Type} [Fintype K] [Fintype L]
    (Y : τ → Sq K) (B : L → Sq K) (ε : ℝ) (i : τ) (a : L) =>
  (SlotTotal Y B ε i)⁻¹ * (SlotLive Y B i a * SlotWeight Y B ε i a))

theorem live_prior (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i)) (i : T) :
    SlotTotal Y B 0 i = 1 := by
  refine Eq.trans ?_ (slot_prior hs hy i)
  refine sum_congr rfl fun a _ => ?_
  by_cases h : B a * Y i = 0 <;> simp [h]

theorem live_total [Nonempty J] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (i : T) :
    1 - ε ≤ SlotTotal Y B ε i ∧ SlotTotal Y B ε i ≤ 1 := by
  constructor
  · calc
      _ = ∑ a, (1-ε) * SlotDim (B a * Y i) := by rw [← mul_sum,slot_prior hs hy,mul_one]
      _ ≤ _ := by
        refine sum_le_sum fun a _ => ?_
        by_cases hz : B a * Y i = 0
        · simp [hz]
        · have ht := (slot_dims hs a).1
          simp only [hz,ite_false,one_mul]
          exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (noisy_sum hs hy i ε).le
    refine sum_le_sum fun a _ => ?_
    exact mul_le_of_le_one_left (noisy_pos hs hy he he' i a).le (by dsimp only; split <;> norm_num)

theorem live_prob [Nonempty J] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (i : T) :
    (∀ a, 0 ≤ SlotProb Y B ε i a) ∧ (∑ a, SlotProb Y B ε i a) = 1 ∧
    (∀ a, B a * Y i = 0 → SlotProb Y B ε i a = 0) ∧
    ∀ a, B a * Y i ≠ 0 → SlotDim (B a * Y i)/2 ≤ SlotProb Y B ε i a ∧
      SlotWeight Y B ε i a = SlotTotal Y B ε i * SlotProb Y B ε i a := by
  have h := live_total hs hy he he' i
  have ht : 0 < SlotTotal Y B ε i := lt_of_lt_of_le (by linarith) h.1
  refine ⟨?_,?_,fun a ha => by simp [ha],?_⟩
  · intro a
    exact mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg (by dsimp only; split <;> norm_num)
      (noisy_pos hs hy he he' i a).le)
  · dsimp only
    rw [← mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · intro a ha
    have hp : SlotProb Y B ε i a = (SlotTotal Y B ε i)⁻¹ * SlotWeight Y B ε i a := by
      simp only [ha,ite_false,one_mul]
    rw [hp,mul_inv_cancel_left₀ ht.ne']
    refine ⟨(noisy_lower hs hy he he' i a).trans ?_,rfl⟩
    exact le_mul_of_one_le_left (noisy_pos hs hy he he' i a).le
      ((one_le_inv₀ ht).mpr h.2)

theorem inactive_total [Nonempty J] (hs : Slots Y B) (hy : ∀ i, IsQuantumState (Y i))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) (i : T) :
    (∑ a, if B a * Y i = 0 then SlotWeight Y B ε i a else 0) ≤ ε := by
  have e : (∑ a, if B a * Y i = 0 then SlotWeight Y B ε i a else 0) +
      SlotTotal Y B ε i = 1 := by
    refine Eq.trans ?_ (noisy_sum hs hy i ε)
    dsimp only
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    split <;> simp
  linarith [(live_total hs hy he he' i).1]

end CentralTargetRates
