import NxGoalIso

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {T D U Q : Type} [Fintype D] [Fintype U] [Fintype Q]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] {e ε b : ℝ}

scoped notation "GoalPull" => (fun {T D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (f : PathFrame D U Q) (Y : T → Sq D) (i : T) =>
  (PathFrame.v f)ᴴ * Y i * PathFrame.v f)

scoped notation "GoalSlot" => (fun {T D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (f : PathFrame D U Q) (Y : T → Sq D) (σ : Sq D) (e : ℝ) (i : T) =>
  GoalPull f (mixedRows Y σ (1-e)) i)

theorem goal_mixed (f : PathFrame D U Q) (Y : T → Sq D) (σ : Sq D) (e : ℝ) (i : T) :
    GoalSlot f Y σ e i =
      mixedRows (GoalPull f Y) (f.vᴴ*σ*f.v) (1-e) i := by
  unfold mixedRows
  dsimp only
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul]

theorem goal_slot_state (f : PathFrame D U Q) {Y : T → Sq D} {σ : Sq D} {i : T}
    (hy : IsQuantumState (Y i)) (hs : IsQuantumState σ) (he : 0 ≤ e) (he' : e ≤ 1) :
    IsQuantumState (GoalSlot f Y σ e i) := by
  have hx : IsQuantumState (mixedRows Y σ (1-e) i) := by
    unfold mixedRows
    rw [sub_sub_cancel]
    exact noise_mix_state hy hs he he'
  simpa only [conjTranspose_conjTranspose] using goal_state f.vᴴ f.rev hx

theorem goal_slot (f : PathFrame D U Q) {P : Sq D} {Y : T → Sq D} {σ : Sq D}
    {i : T} {γ : ℝ} (hf : f.vᴴ * P * f.v = FloorP U Q)
    (hy : IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : LinearMap.range (Y i).mulVecLin = LinearMap.range P.mulVecLin)
    (he : 0 ≤ e) (he' : e ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1) (hl : γ ≤ ε) :
    let X := NoiseMap Q f.u γ (GoalSlot f Y σ e i)
    let V := f.v * X * f.vᴴ
    IsQuantumState V ∧ LinearMap.range V.mulVecLin = LinearMap.range (Y i).mulVecLin ∧
      ‖V-Y i‖ ≤ 2*e+2*ε := by
  have hy' : IsQuantumState (GoalPull f Y i) := by
    simpa only [conjTranspose_conjTranspose] using goal_state f.vᴴ f.rev hy
  have hs' : IsQuantumState (f.vᴴ*σ*f.v) := by
    simpa only [conjTranspose_conjTranspose] using goal_state f.vᴴ f.rev hs
  have hr' : LinearMap.range (GoalPull f Y i).mulVecLin =
      LinearMap.range (FloorP U Q).mulVecLin := by
    simpa only [conjTranspose_conjTranspose,hf] using goal_range f.vᴴ f.rev hr
  rw [goal_mixed]
  obtain ⟨h₁,h₂,h₃⟩ := noise_mixed (Y := GoalPull f Y) (i := i) f.u hg hg' he he' hy' hs' hr'
  refine ⟨goal_state f.v f.col h₁,?_,?_⟩
  · have hx := goal_range f.v f.col h₂
    rwa [goal_cancel f.v f.row] at hx
  have hn := (goal_norm f.v f.col _).trans h₃
  rw [Matrix.mul_sub,Matrix.sub_mul,goal_cancel f.v f.row] at hn
  exact hn.trans (by linarith only [hl])

end NoncommutingTargetRates
