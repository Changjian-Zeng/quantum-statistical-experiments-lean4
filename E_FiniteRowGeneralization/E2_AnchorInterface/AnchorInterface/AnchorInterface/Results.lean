import AnchorInterface.Sample
import OuterComparison.OuterEquivalence
import InteriorConversion

namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter
open scoped Kronecker
set_option maxHeartbeats 1300000

variable {l a b : ℕ} {X : Fin l → Sq (Fin a)} {Y : Fin l → Sq (Fin b)} {o : Fin l}
    {P : Sq (Fin a)} {Q : Sq (Fin b)}

theorem anchor_nearby_iff (hy : ∀ i, IsQuantumState (Y i)) (o : Fin l)
    (S : (Fin l → Sq (Fin b)) → Prop) :
    NearbyBlocks Y o S ↔ ∀ ε : ℝ, 0 < ε → NearTarget Y hy o ε S := by
  constructor
  · intro h ε hε
    obtain ⟨Z,⟨hz,e,p⟩,v⟩ := h ε hε
    refine ⟨Z,hz,e,?_,p⟩
    intro i
    rw [← halfTrace_sub]
    exact v i
  · intro h ε hε
    obtain ⟨Z,hz,e,v,p⟩ := h ε hε
    refine ⟨Z,⟨hz,e,p⟩,fun i => ?_⟩
    rw [halfTrace_sub (hz i).1.1 (hy i).1.1]
    exact v i

theorem anchor_common_iff (X : Fin l → Sq (Fin a)) (hy : ∀ i, IsQuantumState (Y i))
    (o : Fin l) :
    NearbyBlocks Y o (CommonReturn X) ↔ ∀ ε : ℝ, 0 < ε → NearCommonReturn X Y hy o ε := by
  rw [anchor_nearby_iff hy]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨Z,hz,e,d,⟨H,f,k,K,hk,hs,t⟩⟩
    exact ⟨H,f,k,K,hk,hs,Z,hz,e,d,t⟩
  · rintro ⟨H,f,k,K,hk,hs,Z,hz,e,d,t⟩
    exact ⟨Z,hz,e,d,H,f,k,K,hk,hs,t⟩

theorem anchor_equal_iff (X : Fin l → Sq (Fin a)) (hy : ∀ i, IsQuantumState (Y i))
    (o : Fin l) :
    NearbyBlocks Y o (EqualBlocks X) ↔ ∀ ε : ℝ, 0 < ε → NearPlain X Y hy o ε := by
  rw [anchor_nearby_iff hy]
  simp only [NearPlain,NearTarget,EqualBlocks,eventually_atTop]

theorem anchor_overlap_criterion (h : OuterRows X Y o P Q) (d : OuterDisjoint X P) :
    (Exact X Y ↔ NearbyBlocks Y o (EqualBlocks X)) ∧
    (Exact X Y ↔ NearbyBlocks Y o (CommonReturn X)) ∧
    (Exact X Y ↔ CommonReturn X Y) ∧ (Exact X Y ↔ EqualBlocks X Y) := by
  have k := outer_anchor_equivalence h d
  refine ⟨k.2.2.2.2.2.trans (anchor_equal_iff X h.target o).symm,
    k.2.2.1.trans (anchor_common_iff X h.target o).symm,k.2.1,?_⟩
  rw [EqualBlocks,eventually_atTop]
  exact k.2.2.2.2.1

theorem anchor_exact_nearby (hy : ∀ i, IsQuantumState (Y i)) (o : Fin l)
    {S : (Fin l → Sq (Fin b)) → Prop} (h : S Y) : NearbyBlocks Y o S :=
  (anchor_nearby_iff hy o S).mpr (outer_near_self hy o h)

/-- The same rows meet every free approximation requirement jointly.
With the first target row protected, the common support requirement fails. -/
theorem anchor_separation_joint :
    EqualBlocks anchorInput anchorGoal ∧ PreparedReturn anchorInput anchorGoal ∧
    CoveredReturn anchorInput anchorGoal ∧
    FreeNear anchorInput anchorGoal (JointReturn anchorInput) ∧
    NearbyBlocks anchorGoal 0 (EqualBlocks anchorInput) ∧
    NearbyBlocks anchorGoal 0 (PreparedReturn anchorInput) ∧
    NearbyBlocks anchorGoal 0 (CoveredReturn anchorInput) ∧
    ¬ NearbyBlocks anchorGoal 0 (CommonReturn anchorInput) := by
  obtain ⟨h,b,w,_⟩ := anchor_sample_comparison
  have e : EqualBlocks anchorInput anchorGoal := eventually_atTop.mpr ⟨2,h⟩
  obtain ⟨H,f,d,K,hk,p,r⟩ := b
  have prepared : PreparedReturn anchorInput anchorGoal :=
    ⟨H,f,d,K,hk,⟨2,by decide,p⟩,r⟩
  have covered := (covered_return_iff_prepared_return anchor_input_state anchor_goal_state).mpr prepared
  have near := anchor_exact_nearby (S := EqualBlocks anchorInput) anchor_goal_state 0 e
  have free : FreeNear anchorInput anchorGoal (EqualBlocks anchorInput) := by
    intro ε hε
    obtain ⟨Z,⟨hz,_,c⟩,v⟩ := near ε hε
    exact ⟨Z,⟨hz,c⟩,v⟩
  have fcmp := free_comparison anchor_input_state anchor_goal_state
  exact ⟨e,prepared,covered,fcmp.1.mp (fcmp.2.1.mpr free),near,
    anchor_exact_nearby anchor_goal_state 0 prepared,
    anchor_exact_nearby anchor_goal_state 0 covered,fun g =>
      (lt_irrefl (1/50 : ℝ)) ((w _).mp
        ((anchor_common_iff anchorInput anchor_goal_state 0).mp g _ (by norm_num)))⟩

theorem anchor_sample_outside :
    ¬ (∀ i, LinearMap.range (anchorGoal i).mulVecLin ≤
      LinearMap.range (anchorGoal 0).mulVecLin) := by
  intro cover
  have t := anchor_comparison anchor_input_state anchor_goal_state 0 cover
  have h := anchor_separation_joint
  exact h.2.2.2.2.2.2.2 (t.2.2.2.1.mp (t.2.2.1.mpr h.2.2.2.2.1))

end QuantumCommon
