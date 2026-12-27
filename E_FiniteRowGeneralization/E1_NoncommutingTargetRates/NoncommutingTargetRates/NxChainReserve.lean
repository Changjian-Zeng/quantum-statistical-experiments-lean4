import NxChain
import NcDelta

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {m l g h : ℕ} {T D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Preorder T] [Fintype T] [DecidableEq T]
    {P : T → Sq D} {γ : T → ℝ} {a ε s : ℝ} {b : T} {p : T → (Unit ⊕ T) → ℝ}

local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "H" => Space m (U ⊕ Q) R
local notation "S" => Super m D Unit Unit
local notation "W" => CPTPMap V H

variable {r : T} {Ω : T → Sq (Fin m → D)}
open scoped Matrix.Norms.L2Operator


variable {L : ℝ}

omit [DecidableEq T] [Preorder T] in
theorem chain_exp_bound (D : Type) [Fintype D] (γ : T → ℝ) :
    ∃ L : ℝ, ∀ i, ∀ d : ℕ, d ≤ Fintype.card D → 1 + Real.log (γ i / d)⁻¹ ≤ L := by
  let w (x : T × ℕ) := 1 + Real.log (γ x.1 / (x.2:ℝ))⁻¹
  have hs := (Set.finite_univ (α := T)).prod (Set.finite_Iic (Fintype.card D))
  obtain ⟨u,hu⟩ := (hs.image w).bddAbove
  exact ⟨u,fun i d hd => hu ⟨(i,d),⟨Set.mem_univ i,hd⟩,rfl⟩⟩

omit [DecidableEq T] [Fintype T] in
theorem chain_reserve (A : T → S) (hc : ∀ i, ChainRow P γ l i (A i)) (hg : ∀ i, 0 < γ i)
    (hL : ∀ i, ∀ d : ℕ, d ≤ Fintype.card D → 1 + Real.log (γ i / d)⁻¹ ≤ L) :
    ∃ r : T → ℝ, (∀ t, 0 < r t) ∧ (∀ t, 1 + Real.log (r t)⁻¹ ≤ L) ∧
      ∀ t, ((1/2:ℝ)*(r t)^m) • ((1:Sq E) ⊗ₖ ManySpace m Unit (P t)) ≤
        choiOnPairs (ActionMap (A t)) := by
  choose k d hd hu hl using fun i => (hc i).reserve
  exact ⟨fun i => γ (k i) / d i,fun i => div_pos (hg (k i)) (Nat.cast_pos.mpr (hd i)),
    fun i => hL (k i) (d i) (hu i),hl⟩

end NoncommutingTargetRates
