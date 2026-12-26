import AngleMass

noncomputable section
namespace AngleExtension
open Set Filter Topology
set_option maxHeartbeats 1500000

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {B : Set E} {L : E →L[ℝ] ℝ} {T : E →L[ℝ] E}

namespace Base
variable (b : Base B L)
include b

theorem average {t : ℝ} (x : ℕ → E) (h : ∀ i, x i ∈ B)
    (q : ∀ i, T (x i) - t • x (i+1) ∈ generated B) :
    (viable B T t).Nonempty := by
  have a (n : ℕ) : T (∑ i ∈ Finset.range n, x i) - t • (∑ i ∈ Finset.range n, x i) +
      t • (x 0 - x n) ∈ generated B := by
    induction n with
    | zero => simpa using b.zero
    | succ n ih =>
      rw [Finset.sum_range_succ,map_add,smul_add]
      convert b.add ih (q n) using 1
      module
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp b.compact
  let A : Set (ℝ × B × B) := {p | T p.2.1.val - t • p.2.1.val +
      p.1 • (t • (x 0 - p.2.2.val)) ∈ generated B}
  have c : IsClosed A := b.closed.preimage (f := fun p : ℝ × B × B =>
    T p.2.1.val - t • p.2.1.val + p.1 • (t • (x 0 - p.2.2.val))) (by fun_prop)
  have u : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace _ c
  have z : (0:ℝ) ∈ Prod.fst '' A := by
    apply u.mem_of_tendsto tendsto_inv_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    have e : (∑ i ∈ Finset.range n, (n:ℝ)⁻¹ • x i) ∈ B := by
      apply b.convex.sum_mem (fun _ _ => (inv_pos.mpr p).le) _ (fun i _ => h i)
      simp [nsmul_eq_mul,p.ne']
    rw [← Finset.smul_sum] at e
    refine ⟨((n:ℝ)⁻¹,⟨_,e⟩,⟨x n,h n⟩),?_,rfl⟩
    simp only [A,mem_ofPred_eq,map_smul]
    convert b.scale (a n) (inv_pos.mpr p).le using 1
    module
  obtain ⟨⟨r,y,w⟩,e,j⟩ := z
  change r = 0 at j
  subst r
  exact ⟨y,y.property,by simpa [A] using e⟩

theorem eigen (q : Preserves B T) : ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ B, T x = r • x := by
  obtain ⟨r,p,h,m⟩ := b.max_level q
  refine ⟨r,p,?_⟩
  by_contra! g
  obtain ⟨t,l,k⟩ := b.gap h g
  obtain ⟨x,w,e⟩ := b.orbit q h (p.trans_lt l) k
  exact l.not_ge (m t (p.trans l.le) (b.average x w e))

end Base
end AngleExtension
