import QuantumCommon.JdRepair
import QuantumCommon.JdDelivery

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {R : Fin 2 → Sq U} {p : Fin 2 → ℝ} {L r : ℝ} {n j b P M : ℕ}
  {S : Fin 2 → Sq (Fin b → G)}

/-- Both the reset package and the ordinary read consume complete groups. -/
theorem jdRepair_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : ∀ i, IsQuantumState (R i)) (hL : 0 ≤ L)
    (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • fcBlock Y b i))
    (hg : Exact (fcBlock X n)
      (fun i => fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • R i)))
    (h : Exact X (ternary (p 0) (p 1)))
    (hj : ∀ i, 0 ≤ p i ^ j ∧ p i ^ j ≤ 1 / (1+L))
    (hb : JdGoal (fcBlock X (n+j)) R (fcBlock Y b) P M P)
    (ha : 0 < n+j) (hp : 0 < P) (hr' : 0 ≤ r)
    (hc : r*((P:ℝ)+M)*↑(n+j) < P*(b:ℝ)) :
    EventuallyFloor (plainBlocks X Y) r := by
  obtain ⟨q,_,hq⟩ := jdRepair_rows (p := p) hx (fcBlock_state hy b) hr hL hS hg h hj
  exact jdRate hx hy hr ⟨q,hq⟩ hb ha hp hr' hc

/-- Fix the detector before choosing the target, ray, block lengths and cost. -/
theorem jdRepair_detect (hx : ∀ i, IsQuantumState (X i))
    (h₀ : ¬ LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin) :
    ∃ a : ℝ, 0 < a ∧ ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      {B : Fin 2 → Sq D} {W : Fin 2 → Sq F} {n b P M : ℕ}
      {S : Fin 2 → Sq (Fin b → D)} {L r : ℝ},
      (∀ i, IsQuantumState (B i)) → (∀ i, IsQuantumState (W i)) → 0 ≤ L →
      (∀ i, LoewnerLE (S i) ((L : ℂ) • fcBlock B b i)) →
      Exact (fcBlock X n)
        (fun i => fromBlocks (S i) 0 0 (((1-(S i).trace.re : ℝ) : ℂ) • W i)) →
      let j := ⌈log (1+L) / a⌉₊
      JdGoal (fcBlock X (n+j)) W (fcBlock B b) P M P →
      0 < n+j → 0 < P → 0 ≤ r → r*((P:ℝ)+M)*↑(n+j) < P*(b:ℝ) →
      EventuallyFloor (plainBlocks X B) r := by
  obtain ⟨a,ha,h⟩ := fcSample_detect hx h₀ h₁
  refine ⟨a,ha,?_⟩
  intro D F _ _ _ _ B W n b P M S L r hy hr hL hS hg j hb hn hp hu hc
  have hj : exp (-((j:ℝ)*a)) ≤ 1/(1+L) := jdRepair_threshold hL ha (Nat.le_ceil _)
  rw [← mul_neg, exp_nat_mul] at hj
  exact jdRepair_rate (p := fun _ => exp (-a)) hx hy hr hL hS hg h
    (fun _ => ⟨pow_nonneg (exp_pos _).le j,hj⟩) hb hn hp hu hc

end QuantumCommon
