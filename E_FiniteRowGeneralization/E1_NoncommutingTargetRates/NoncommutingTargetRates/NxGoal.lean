import NxGoalDelta

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {T D U Q : Type} [Fintype D] [Fintype U] [Fintype Q]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] {e ε b : ℝ}

variable {P Y : T → Sq D} {γ : T → ℝ} {Ω : T → Sq (Fin m → D)} {σ : Sq D}

theorem ChainGoal.target {i : T} {A : Super m D Unit Unit} (h : ChainGoal P γ Ω i A)
    (hg : ∀ k, 0 < γ k) (hg' : ∀ k, γ k ≤ 1) (hl : ∀ k, γ k ≤ ε)
    (he : 0 ≤ e) (he' : e ≤ 1) (ho : IsQuantumState (Ω i))
    (hy : IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : LinearMap.range (Y i).mulVecLin = LinearMap.range (P i).mulVecLin)
    (hc : SplitCost (Ω i - tensorPowerMat (mixedRows Y σ (1-e) i) m) b) :
    ∃ V : Sq D, IsQuantumState V ∧
      LinearMap.range V.mulVecLin = LinearMap.range (Y i).mulVecLin ∧ ‖V - Y i‖ ≤ 2*e+2*ε ∧
      let Z := ManySpace m Unit V - ActionMap A (Ω i ⊗ₖ (1:Sq Unit))
      ManySpace m Unit (P i) * Z = Z ∧ Zᴴ = Z ∧ Z.trace = 0 ∧ ‖Z‖ ≤ b := by
  obtain ⟨k,U,Q,_,_,_,_,f,hf,ha⟩ := h
  obtain ⟨hv,hr',hn⟩ := goal_slot (Y := Y) (i := i) f hf hy hs hr he he' (hg k) (hg' k) (hl k)
  refine ⟨_,hv,hr',hn,?_⟩
  rw [ha]
  exact goal_delta f hf (hg k).le (hg' k)
    (goal_slot_state (Y := Y) (i := i) f hy hs he he') ho hc

theorem chain_targets {A : T → Super m D Unit Unit} (h : ∀ i, ChainGoal P γ Ω i (A i))
    (hg : ∀ k, 0 < γ k) (hg' : ∀ k, γ k ≤ 1) (hl : ∀ k, γ k ≤ ε)
    (he : 0 ≤ e) (he' : e ≤ 1) (ho : ∀ i, IsQuantumState (Ω i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : ∀ i, LinearMap.range (Y i).mulVecLin = LinearMap.range (P i).mulVecLin)
    (hc : ∀ i, SplitCost (Ω i - tensorPowerMat (mixedRows Y σ (1-e) i) m) b) :
    ∃ V : T → Sq D, (∀ i, IsQuantumState (V i)) ∧
      (∀ i, LinearMap.range (V i).mulVecLin = LinearMap.range (Y i).mulVecLin) ∧
      (∀ i, ‖V i - Y i‖ ≤ 2*e+2*ε) ∧
      let Z := fun i => ManySpace m Unit (V i) - ActionMap (A i) (Ω i ⊗ₖ (1:Sq Unit))
      (∀ i, ManySpace m Unit (P i) * Z i = Z i) ∧ (∀ i, (Z i)ᴴ = Z i) ∧
        (∀ i, (Z i).trace = 0) ∧ ∀ i, ‖Z i‖ ≤ b := by
  choose V hv hr' hn hz using fun i => (h i).target hg hg' hl he he' (ho i) (hy i) hs
    (hr i) (hc i)
  exact ⟨V,hv,hr',hn,fun i => (hz i).1,fun i => (hz i).2.1,
    fun i => (hz i).2.2.1,fun i => (hz i).2.2.2⟩

end NoncommutingTargetRates
