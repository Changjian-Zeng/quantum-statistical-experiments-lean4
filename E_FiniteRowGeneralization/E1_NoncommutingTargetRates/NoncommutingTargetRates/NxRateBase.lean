import NxSchedule
import CtRates
import NxStep
import NxInd
import NxCross

namespace NoncommutingTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open CentralTargetRates DirectionalCalibration SymmetricCondition
open scoped ENNReal Kronecker
variable {T I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J} {τ : Sq I} {σ : Sq J}

theorem rate_empty [IsEmpty T] [Nonempty J] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (plainBlocks X Y) = ⊤ ∧ freeRate X Y = ⊤ := by
  have hh : ⊤ ≤ asymptoticRateOf (plainBlocks X Y) := by
    refine limit_bound.mpr fun r hr _ => limit_lower hx hy hr fun η hη => ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨n,hn,?_,CPTPMap.depolarizing _ _,fun i => isEmptyElim i⟩
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  exact ⟨top_unique hh,top_unique (hh.trans (ordinary_le_free X hy))⟩

variable [Fintype T] [DecidableEq T]

theorem rate_arc_empty [IsEmpty T] (A B : PacketSystems.States T) :
    PacketSystems.arcInf A B = ⊤ := by
  apply top_unique
  refine limit_bound.mpr fun r _ _ => PacketSystems.arcInf_iff.mpr ?_
  rintro (⟨c,_,e,_⟩ | ⟨i,_,_,_,_,_⟩)
  · simp at e
  exact False.elim (isEmptyElim i)

theorem rate_interior [Nonempty I] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) :
    freeRate X Y = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
        PacketSystems.arcInf (PacketSystems.inside hx hτ t) (PacketSystems.inside hy hσ b) := by
  cases isEmpty_or_nonempty T with
  | inr h => exact PacketSystems.interior_formula hx hy hτ hσ
  | inl h =>
    rw [(rate_empty hx hy).2]
    apply le_antisymm _ le_top
    refine le_iInf fun b => le_iSup_of_le
      (⟨1/2,by norm_num⟩ : Set.Ioo (0:ℝ) 1) ?_
    exact (rate_arc_empty _ _).ge

theorem prepared_of_free [Nonempty T] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsFaithfulState σ) (hf : 0 < freeRate X Y) : Prepared X Y :=
  prepare_of_tests hx hy
    ⟨positive_equal hx hf, positive_support hx hy hf, cross_free hx hy hσ hf⟩

theorem rate_schedule [Preorder T] [Nonempty T] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hi : Function.Injective X) (hσ : IsFaithfulState σ)
    (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y := by
  refine le_antisymm (ordinary_le_free X hy) (limit_bound.mpr fun r hr hf => ?_)
  have hf' := (ENNReal.ofReal_pos.mpr hr).trans hf
  obtain ⟨c,hc,hY⟩ := prepared_of_free hx hy hσ hf'
  have stable := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have hpos := (positive_iff_one stable).mpr ⟨c,hc,(plain_one_iff X Y c).mpr hY⟩
  exact limit_lower hx hy hr (fun _ => schedule_blocks hx hy hi hσ ho hpos
    (ind_encode encoder_step hy ho) (ind_supplied encoder_step hy) hr hf)

omit [DecidableEq T] in
theorem strict_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : 1 < asymptoticRateOf (plainBlocks X Y)) :
    (∀ᶠ n : ℕ in atTop, plainBlocks X Y n n) ∧
    (∀ᶠ n : ℕ in atTop, ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (X i) (n+n)) K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) ∧ PreparedReturn X Y :=
  strict_equal_cyclic hx hy h

end NoncommutingTargetRates
