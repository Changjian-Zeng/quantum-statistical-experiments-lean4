import NxGoalSlot

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {T D U Q : Type} [Fintype D] [Fintype U] [Fintype Q]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] {e ε b : ℝ}

theorem goal_power (m : ℕ) (f : PathFrame D U Q) (X : Sq D) :
    WordBack f (tensorPowerMat X m) = tensorPowerMat (f.vᴴ * X * f.v) m := by
  change (FrameWord m f.v)ᴴ * FrameWord m X * FrameWord m f.v =
    FrameWord m (f.vᴴ*X*f.v)
  rw [word_frame_star,word_frame_mul,word_frame_mul]

theorem goal_power_cost (f : PathFrame D U Q) {Ω : Sq (Fin m → D)} {X : Sq D}
    (hc : SplitCost (Ω - tensorPowerMat X m) b) :
    SplitCost (WordBack f Ω - tensorPowerMat (f.vᴴ*X*f.v) m) b := by
  have hg : (FrameWord m f.v)ᴴᴴ * (FrameWord m f.v)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose,word_frame_star,word_frame_mul,f.row]
    exact tensorPowerMat_one m
  have h := goal_cost _ hg hc
  rw [conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul] at h
  rwa [← goal_power]

theorem goal_space (m : ℕ) (f : PathFrame D U Q) (Z : Sq (U ⊕ Q)) :
    SpaceSend f (ManySpace m Unit Z) = ManySpace m Unit (f.v*Z*f.vᴴ) := by
  have hz : FloorTensor (fun _ : Fin m => Z) (1:Sq Unit) = ManySpace m Unit Z :=
    floor_tensor_const _ _ _
  rw [← hz]
  exact (frame_conj f.v (fun _ : Fin m => Z) (1:Sq Unit)).trans (floor_tensor_const _ _ _)

theorem goal_send (f : PathFrame D U Q) {P : Sq D} (hp : f.vᴴ * P * f.v = FloorP U Q)
    {Z : Sq (Space m (U ⊕ Q) Unit)} (hz : ManySpace m Unit (FloorP U Q) * Z = Z)
    (ha : Zᴴ = Z) (ht : Z.trace = 0) (hn : ‖Z‖ ≤ b) :
    let R := SpaceSend f Z
    ManySpace m Unit P * R = R ∧ Rᴴ = R ∧ R.trace = 0 ∧ ‖R‖ ≤ b := by
  have hg := frame_gram m Unit f.v f.col
  have hh : f.v * FloorP U Q = P * f.v := by
    rw [← hp,← Matrix.mul_assoc,← Matrix.mul_assoc,f.row,Matrix.one_mul]
  refine ⟨?_,?_,?_,(goal_norm _ hg Z).trans hn⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← frame_push m Unit _ _ _ hh,
      Matrix.mul_assoc _ (ManySpace m Unit (FloorP U Q)),hz]
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha,← Matrix.mul_assoc]
  rw [trace_mul_cycle,hg,Matrix.one_mul,ht]

theorem goal_delta (f : PathFrame D U Q) {P : Sq D} (hp : f.vᴴ * P * f.v = FloorP U Q)
    {Ω : Sq (Fin m → D)} {X : Sq D} {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ha : IsQuantumState (f.vᴴ*X*f.v)) (ho : IsQuantumState Ω)
    (hc : SplitCost (Ω - tensorPowerMat X m) b) :
    let V := f.v * NoiseMap Q f.u γ (f.vᴴ*X*f.v) * f.vᴴ
    let Z := ManySpace m Unit V -
      SpaceSend f (NoisePower m Q f.u γ (WordBack f Ω ⊗ₖ (1:Sq Unit)))
    ManySpace m Unit P * Z = Z ∧ Zᴴ = Z ∧ Z.trace = 0 ∧ ‖Z‖ ≤ b := by
  obtain ⟨hz,hz',ht,hn⟩ := rare_delta f.u hg hg' ha (word_back_state f ho) (goal_power_cost f hc)
  have hu := goal_send f hp hz hz' ht hn
  have hd : SpaceSend f (RareDiff f.u γ (f.vᴴ*X*f.v) (WordBack f Ω)) =
      ManySpace m Unit (f.v * NoiseMap Q f.u γ (f.vᴴ*X*f.v) * f.vᴴ) -
        SpaceSend f (NoisePower m Q f.u γ (WordBack f Ω ⊗ₖ (1:Sq Unit))) := by
    rw [← goal_space]
    dsimp only
    rw [Matrix.mul_sub,Matrix.sub_mul]
  rwa [hd] at hu

end NoncommutingTargetRates
