import TangentBranch

noncomputable section
namespace PacketSystems
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge PinnedRates OrderFamily
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2100000

variable {L : Type} {b : L} {Z Y : States L} {η : ℝ}

def Repaired (b : L) (Z Y : Packet L) (s η : ℝ) : Prop :=
  ∃ (A : L → Sq Y.D) (F : L → Sq Unit) (z : ℝ),
    (∀ i, (A i).PosDef) ∧ (∀ i, (F i).PosDef) ∧
    (Y.val b - A b).PosDef ∧ (Y.val b - A b).trace.re ≤ η ∧
    (∀ i, A i ≤ exp s • Y.val i) ∧
    0 < z ∧ F b = z • (1:Sq Unit) ∧ (∀ i, F i ≤ 1) ∧
    Exact Z.val (fun i => fromBlocks (A i) 0 0 (F i))

def Outputs (Z Y : States L) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ Γ : CPTPMap (Fin n → Z.val.val.D) (Fin n → Y.val.val.D), ∀ i,
      (Γ.apply (tensorPowerMat (Z.val.val.val i) n)).PosDef ∧
      Γ.apply (tensorPowerMat (Z.val.val.val i) n) ≤
        Real.exp (δ*n) • tensorPowerMat (Y.val.val.val i) n

theorem output_repair [Finite L] (b : L) (h : Outputs Z Y) (hp : 0 < η) (hu : η < 1) :
    ∀ᶠ n : ℕ in atTop, Repaired b (many Z n).val.val (many Y n).val.val (η*n) η := by
  obtain ⟨ε,pe,k⟩ := success_maps Y.val.val b (Y.property b) hp hu
  let δ := min ε (η/2)
  have pd : 0 < δ := lt_min pe (half_pos hp)
  filter_upwards [k,h δ pd] with n hn g
  obtain ⟨Γ,c⟩ := g
  let R := fun i => Γ.apply (tensorPowerMat (Z.val.val.val i) n)
  have pr (i : L) : (R i).PosDef := (c i).1
  have tr (i : L) : (R i).trace = 1 :=
    (Γ.apply_trace _).trans ((many Z n).property i)
  have st : IsQuantumState (R b) := ⟨(pr b).posSemidef,tr b⟩
  have cap : R b ≤ exp (ε*n) • tensorPowerMat (Y.val.val.val b) n :=
    (c b).2.trans (smul_le_smul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
      (tensorPowerMat_posDef (Y.val.val.hp b) n).posSemidef.nonneg)
  obtain ⟨E,fE,S,a,p,z,v,d,w⟩ := hn (R b) st cap
  obtain ⟨F,Φ,e,kf,u⟩ := split_channel st S d z
  refine ⟨fun i => diffApply S (R i),fun i => F (R i),_,
    fun i => map_definite S st.1 (pr i) a,fun i => (u _ (pr i) (tr i)).1,
    p,?_,?_,z,kf,fun i => (u _ (pr i) (tr i)).2,Φ.comp Γ,fun i => ?_⟩
  · rw [Matrix.trace_sub,(many Y n).property,Complex.sub_re,Complex.one_re]
    exact v
  · intro i
    have a := diff_apply_mono S (c i).2
    have e : ∀ x : ℝ, ∀ M, diffApply S (x • M) = x • diffApply S M := by
      intro x M
      simp only [diffApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    rw [e] at a
    have l := a.trans (smul_le_smul_of_nonneg_left (w i) (exp_pos _).le)
    rw [smul_smul,← exp_add] at l
    have q : δ ≤ η/2 := min_le_right _ _
    have le : δ*n+η/2*n ≤ η*n := by
      linarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) n)]
    exact l.trans (smul_le_smul_of_nonneg_right (exp_le_exp.mpr le)
      (tensorPowerMat_posDef (Y.val.val.hp i) n).posSemidef.nonneg)
  exact (CPTPMap.comp_apply Φ Γ (tensorPowerMat (Z.val.val.val i) n)).trans (e _)

end PacketSystems
