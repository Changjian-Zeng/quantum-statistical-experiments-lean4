import NxCrossNear

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n k l : ℕ} {r a : ℝ} {T I D : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D} {A B : Set T}
local notation "W" => Fin m → D
local notation "R" => Fin n → I
variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]

theorem cross_free (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsFaithfulState σ) (hf : 0 < freeRate X Y) :
    ∀ A B, Crosses X A B → Crosses Y A B := by
  intro A B h
  obtain ⟨u,v,hu,hv,hu',hv',hne⟩ := cross_unit h
  obtain ⟨q,hq,hq'⟩ := exists_between hf
  have hn := (hq'.trans_le le_top).ne
  have hr := ENNReal.toReal_pos hq.ne' hn
  have hr' := (ENNReal.ofReal_toReal hn).trans_lt hq'
  let P := fun i => Ortho (LinearMap.range (Y i).mulVecLin)
  have hp : ∀ i, P i * P i = P i := fun i => (ortho_spec _).2.1
  obtain ⟨n,m,l,F,hm,hF,hfix⟩ := cross_near hx hy hσ hr hr' (norm_pos_iff.mpr hne)
    P hp (fun i => range_fix (Y i))
  obtain ⟨k,hk⟩ := cross_effect F hu' hv' hF
  exact cross_original (cross_adaptive hp (cross_rare F hx hfix k hu)
    (cross_rare F hx hfix k hv) hm hk)

end NoncommutingTargetRates
