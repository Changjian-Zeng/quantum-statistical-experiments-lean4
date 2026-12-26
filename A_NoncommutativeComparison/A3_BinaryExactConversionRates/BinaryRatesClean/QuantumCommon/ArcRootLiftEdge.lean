import QuantumCommon.ArcRootLift

/-! A tensor-power experiment shows why both ranks matter in unit-rate rigidity. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I τ : Type} [Fintype I] [DecidableEq I] {X : τ → Sq I}
    {F G : ℕ → ℕ → Prop} {k : ℕ}

theorem arcRootLift_tensor_exchange (X : τ → Sq I) (k : ℕ) :
    let Y := fun i => tensorPowerMat (X i) k
    plainBlocks X Y k 1 ∧ plainBlocks Y X 1 k := by
  intro Y
  exact ⟨(plain_one_iff X Y k).mpr (exact_id Y),
    (plain_one_iff Y Y 1).mp (show plainBlocks Y Y 1 1 from exact_id _)⟩

/-- Any nonconstant faithful qubit family has reciprocal rates with its
higher tensor powers, while one input cannot yield even a single output. -/
theorem arcRootLift_tensor (i j : τ) (hx : ∀ t, State (X t)) (hne : X i ≠ X j)
    (hk : 1 < k)
    (hf : IndexPolicy X (fun t => tensorPowerMat (X t) k) F)
    (hg : IndexPolicy (fun t => tensorPowerMat (X t) k) X G) :
    let Y := fun t => tensorPowerMat (X t) k
    (∀ t, State (Y t)) ∧ IsLUB (eventualRates F) (1 / (k:ℝ)) ∧
      IsLUB (eventualRates G) (k:ℝ) ∧ ¬ Exact X Y ∧ Exact Y X := by
  intro Y
  have hX := indexState_quantum hx
  have hy (t : τ) : State (Y t) :=
    ⟨tensorPowerMat_posDef (hx t).1 k,(tensorPowerMat_isQuantumState (hX t) k).2⟩
  have hY := indexState_quantum hy
  obtain ⟨a,b⟩ := arcRootLift_tensor_exchange X k
  have e := mean_exchange_lubs i j hX hY (fun t => indexState_supported hx t i)
    hne.symm (Nat.zero_lt_of_lt hk) Nat.one_pos a b
    (indexPolicy_between i hf) (indexPolicy_between i hg)
  rw [Nat.cast_one,div_one] at e
  refine ⟨hy,e.1,e.2,?_,(plain_one_iff X X k).mp
    (discard_power X (fun t => (hx t).2) hk.le)⟩
  intro h
  have v := mean_between_lower i hX hY (indexPolicy_between i hf) Nat.one_pos
    (indexExact_one h) _ e.1.1
  rw [Nat.cast_one,div_one] at v
  have h₁ : (1:ℝ) < k := by exact_mod_cast hk
  have h₂ := (le_div_iff₀ (zero_lt_one.trans h₁)).mp v
  exact h₁.not_ge (by simpa using h₂)

end QuantumCommon
