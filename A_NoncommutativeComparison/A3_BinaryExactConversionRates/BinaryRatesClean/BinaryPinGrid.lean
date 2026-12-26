import BinaryPinJoint

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon BlockDiagMemory QCert WordFixed AnchorLift
open JointGrid (Full)
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)
include hz hy hZ hY

theorem pinned_grid_plan (k₀ : ℕ) : PinnedGrid u v k₀ ↔ PinnedPlan u v k₀ 0 := by
  refine ⟨fun grid => ?_,plan_grid⟩
  have q := pinned_zero hz hy hZ hY grid
  rw [reverse_limit] at q
  exact single_pin_plan hz hy hZ hY u v
    ((single_pin_level hz hy hZ hY u v k₀ le_rfl).mp q.le)

theorem pinned_grid_physical (k₀ : ℕ) :
    PinnedGrid u v k₀ ↔
      ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ t : ℝ, 0 < t →
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
        (H : Sq J) (M : WeakSlots k → Sq J) (Φ : CPTPMap (u.F × J) (v.F × J)),
        H.PosDef ∧ IsQuantumState H ∧ (∀ i, (M i).PosDef) ∧
        Φ.apply (baseState u ⊗ₖ H) = baseState v ⊗ₖ H ∧
        ∀ i, Full Φ (weakRoot u k i ⊗ₖ M i) (weakRoot v k i ⊗ₖ M i) (weakPower k i) t := by
  rw [pinned_grid_plan hz hy hZ hY u v k₀]
  constructor
  · intro p k ge hk t ht
    obtain ⟨J,f,d,n,H,M,Φ,h,m,e,s⟩ := p k ge hk t ht
    obtain ⟨A,ha,st,r⟩ := normalize_aux h e
    exact ⟨J,f,d,n,A,M,Φ,ha,st,m,r,s⟩
  · intro p k ge hk t ht
    obtain ⟨J,f,d,n,H,M,Φ,h,_,m,e,s⟩ := p k ge hk t ht
    exact ⟨J,f,d,n,H,M,Φ,h,m,e,s⟩

theorem pinned_grid_bound (k₀ : ℕ) :
    PinnedGrid u v k₀ ↔ GridBound hz hy u v k₀ 1 := by
  rw [← single_pin_cost hz hy hZ hY u v k₀]
  constructor
  · intro p
    rw [← reverse_limit]
    exact pinned_zero hz hy hZ hY p
  · intro p
    exact plan_grid (single_pin_plan hz hy hZ hY u v
      ((single_pin_level hz hy hZ hY u v k₀ le_rfl).mp p.le))

end PinnedRates
#print axioms PinnedRates.pinned_grid_plan
#print axioms PinnedRates.pinned_grid_physical
#print axioms PinnedRates.pinned_grid_bound
