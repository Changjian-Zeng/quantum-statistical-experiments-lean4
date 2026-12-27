import OuterComparison.OuterOrdinary
import OuterComparison.OrderCutContinuity

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

theorem outer_blocks_necessary (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : OuterProjection (X o) P) (hq : OuterProjection (Y o) Q)
    {n m : ℕ} (h : outerBlocks X Y o n m) :
    ∀ i, outerInside P X i ^ n ≤ outerInside Q Y i ^ m := by
  obtain ⟨H,f,d,K,hk,hs,t⟩ := h
  have v := outer_power_projection (hy o) hq m
  have b := outer_directed_comparison (X := outerWords X n) (Z := outerWords Y m) (o := o)
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) (outer_power_projection (hx o) hp n)
    v.1 v.2.1 v.2.2.1 hk hs t
  intro i
  have a := b.1 i
  rwa [outer_mass_words hx hp,outer_mass_words hy hq,sub_le_sub_iff_left] at a

theorem outer_rate_necessary (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : OuterProjection (X o) P) (hq : OuterProjection (Y o) Q) {t : ℝ} (ht : 0 ≤ t)
    (h : EventuallyFloor (outerBlocks X Y o) t) :
    ∀ n : ℕ, 0 < n → ∀ i, outerInside P X i ^ n ≤ outerInside Q Y i ^ ⌊t * n⌋₊ := by
  have x := outer_inside_range hx hp
  have y := outer_inside_range hy hq
  obtain ⟨N,b⟩ := h
  apply (outer_power_rate (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (y i).1) (fun i => (y i).2) ht).mpr
  exact (outer_power_eventual (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (y i).1) (fun i => (y i).2) ht).mp
    ⟨N,fun n hn => outer_blocks_necessary hx hy hp hq (b n hn)⟩

/-- The comparison applies even if the perturbed states have new support,
lack the target decomposition and depend on the tolerance. -/
theorem outer_near_necessary (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : OuterProjection (X o) P) (hq : OuterProjection (Y o) Q) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → NearTarget Y hy o ε (fun Z => EventuallyFloor (outerBlocks X Z o) t)) :
    OuterSlopes (outerInside P X) (outerInside Q Y) t := by
  have x := outer_inside_range hx hp
  have y := outer_inside_range hy hq
  apply (outer_power_rate (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (y i).1) (fun i => (y i).2) ht).mp
  intro n hn
  apply outer_power_limit_rows
  intro ε hε
  obtain ⟨Z,hz,e,b,c⟩ := h ε hε
  have z : OuterProjection (Z o) Q := e.symm ▸ hq
  refine ⟨outerInside Q Z,fun i => ?_,outer_rate_necessary hx hz hp z ht c n hn⟩
  rw [outerInside,outerInside,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (outer_projection_deviation hz hy hq.1 hq.2.1 i).trans_lt (b i)

theorem outer_near_self (hy : ∀ i, IsQuantumState (Y i)) (o : τ)
    {S : (τ → Sq J) → Prop} (s : S Y) :
    ∀ ε : ℝ, 0 < ε → NearTarget Y hy o ε S := by
  intro ε hε
  refine ⟨Y,hy,rfl,fun i => lt_of_le_of_lt ?_ hε,s⟩
  exact (outer_test_iff (hy i) (hy i)).mpr (fun E _ => by simp)

theorem outer_nested_near [Fintype τ] (h : OuterRows X Y o P Q) {t : ℝ} (ht : 0 ≤ t) :
    (∀ ε : ℝ, 0 < ε → NearTarget Y h.target o ε
      (fun Z => EventuallyFloor (outerBlocks X Z o) t)) ↔ EventuallyFloor (outerBlocks X Y o) t :=
  ⟨fun b => (outer_rates h ht).1.mpr
    (outer_near_necessary h.input h.target h.sourceProjection h.targetProjection ht b),
    fun b => outer_near_self h.target o b⟩

theorem outer_from_exact (hx : ∀ i, IsQuantumState (X i)) (o : τ)
    {n m : ℕ} (h : plainBlocks X Y n m) : outerBlocks X Y o n m :=
  outer_common_nested o (outer_exact_return o
    (fun i => tensorPowerMat_isQuantumState (hx i) n) h)

theorem outer_plain_near [Fintype τ] (h : OuterRows X Y o P Q) (d : OuterDisjoint X P)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ ε : ℝ, 0 < ε → NearTarget Y h.target o ε
      (fun Z => EventuallyFloor (plainBlocks X Z) t)) ↔ EventuallyFloor (plainBlocks X Y) t := by
  constructor
  · intro a
    rw [(outer_disjoint_blocks h d).1]
    apply (outer_nested_near h ht).mp
    intro ε hε
    obtain ⟨Z,hz,e,b,N,c⟩ := a ε hε
    exact ⟨Z,hz,e,b,N,fun n hn => outer_from_exact h.input o (c n hn)⟩
  · exact fun b => outer_near_self h.target o b

theorem outer_common_blocks_near [Fintype τ] (h : OuterRows X Y o P Q)
    (d : OuterDisjoint X P) {t : ℝ} (ht : 0 ≤ t) :
    (∀ ε : ℝ, 0 < ε → NearTarget Y h.target o ε
      (fun Z => EventuallyFloor (outerCommonBlocks X Z) t)) ↔
      EventuallyFloor (plainBlocks X Y) t := by
  constructor
  · intro a
    rw [(outer_disjoint_blocks h d).1]
    apply (outer_nested_near h ht).mp
    intro ε hε
    obtain ⟨Z,hz,e,b,N,c⟩ := a ε hε
    exact ⟨Z,hz,e,b,N,fun n hn => outer_common_nested o (c n hn)⟩
  · intro b
    rw [(outer_disjoint_blocks h d).2.1] at b
    exact outer_near_self h.target o b

end QuantumCommon
