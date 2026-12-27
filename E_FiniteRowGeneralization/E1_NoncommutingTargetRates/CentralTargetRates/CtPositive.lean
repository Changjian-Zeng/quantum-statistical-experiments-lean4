import CtRead
import CtConsequences

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open DirectionalCalibration

variable [Fintype T] [Nonempty J]

theorem central_prepared (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hc : Central Y) (hr : 0 < freeRate X Y) : Prepared X Y := by
  classical
  obtain ⟨D,f,e,n,B,hb⟩ := slots_exist hc
  refine prepare_of_tests hx hy ⟨positive_equal hx hr,positive_support hx hy hr,?_⟩
  intro U V cross
  obtain ⟨a,ha⟩ := reserve_common X Y hx hr _ (slot_channel hb)
    (fun i => {a | B a * Y i ≠ 0}) (by
      intro i d hd
      have h : B d * Y i = 0 := not_not.mp hd
      simp [h]) U V cross
  obtain ⟨v,hv⟩ := Function.ne_iff.mp (show (B a).mulVec ≠ (0 : Sq J).mulVec from fun he => hb.ne a (Matrix.mulVec_injective he))
  rw [Matrix.zero_mulVec] at hv
  let w := B a *ᵥ v
  have h (i : T) (hi : i ∈ U ∪ V) : w ∈ LinearMap.range (Y i).mulVecLin :=
    slot_range hb i a (ha i hi) ⟨v,rfl⟩
  exact ⟨w,w,fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi),
    fun he => hv (dotProduct_star_self_eq_zero.mp he)⟩

theorem central_positive_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hc : Central Y) :
    0 < asymptoticRateOf (plainBlocks X Y) ↔ 0 < freeRate X Y := by
  refine ⟨fun h => h.trans_le (ordinary_le_free X hy),fun h => ?_⟩
  obtain ⟨n,hn,g⟩ := central_prepared hx hy hc h
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  exact lt_of_lt_of_le (b := ENNReal.ofReal ((↑(1:ℕ):ℝ) / n))
    (ENNReal.ofReal_pos.mpr (by positivity))
    (le_sSup ⟨_,⟨n,1,hn,(plain_one_iff X Y n).mpr g,rfl⟩,rfl⟩)

omit [Nonempty J] in
theorem central_reserve (hx : ∀ i, IsQuantumState (X i))
    (hr : 0 < freeRate X Y) [Fintype D] [DecidableEq D] [Nonempty D]
    {B : D → Sq J} (hb : Slots Y B) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : T → D → ℂ,
      Exact (fun i => tensorPowerMat (X i) b) (fun i => diagonal (p i)) ∧
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧
      (∀ i a, B a * Y i = 0 → p i a = 0) ∧
      ∀ k : ℕ, let Z := fun i => ∑ a, p i a • tensorPowerMat ((B a).trace⁻¹ • B a) k
        Exact (fun i => tensorPowerMat (X i) b) Z ∧
        (∀ i, IsQuantumState (Z i)) ∧ ∀ i, LinearMap.range (Z i).mulVecLin ≤
          LinearMap.range (tensorPowerMat (Y i) k).mulVecLin := by
  have hh := reserve_at_positive hx hr _ (slot_channel hb) (fun i => {a | B a * Y i ≠ 0})
    (by
      intro i d hd
      have h : B d * Y i = 0 := not_not.mp hd
      simp [h])
    _ (slot_state hb) (by
      rintro i a ha _ ⟨v,rfl⟩
      rw [mulVecLin_apply,smul_mulVec]
      exact Submodule.smul_mem _ _ (slot_range hb i a ha ⟨v,rfl⟩))
  simpa using hh

end CentralTargetRates
