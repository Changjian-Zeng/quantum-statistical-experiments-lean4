import InteriorRank
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace LieMemory
open Module Metric Filter Topology MeasureTheory
variable {p : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Fin p → ℝ → F} {Ω : Set ℝ} {x : Fin p → ℝ}

theorem distinct_sites (op : IsOpen Ω) (hx : ∀ i, x i ∈ Ω)
    (he : ∀ i, Continuous (E i))
    (li : LinearIndependent ℝ (fun i => E i (x i))) :
    ∃ y : Fin p → ℝ, Function.Injective y ∧ (∀ i, y i ∈ Ω) ∧
      LinearIndependent ℝ (fun i => E i (y i)) := by
  let z := fun t : ℝ => fun i : Fin p => x i + t * (i.val:ℝ)
  have h (i : Fin p) : Tendsto (fun t => z t i) (𝓝[>] 0) (𝓝 (x i)) := by
    have c : Continuous (fun t => z t i) := by unfold z; fun_prop
    simpa [z] using c.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have ne : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Fin p, i ≠ j → z t i ≠ z t j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases a : x i = x j
    · filter_upwards [self_mem_nhdsWithin] with t ht u v
      unfold z at v
      rw [a] at v
      apply u
      apply Fin.ext
      exact_mod_cast mul_left_cancel₀ (ne_of_gt (show 0 < t from ht)) (add_left_cancel v)
    exact (((h i).sub (h j)).eventually_ne (sub_ne_zero.mpr a)).mono fun _ e _ => sub_ne_zero.mp e
  have mem : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, z t i ∈ Ω :=
    eventually_all.mpr fun i => (h i).eventually (op.mem_nhds (hx i))
  have lim : Tendsto (fun t i => E i (z t i)) (𝓝[>] (0:ℝ)) (𝓝 (fun i => E i (x i))) :=
    tendsto_pi_nhds.mpr fun i => (he i).continuousAt.tendsto.comp (h i)
  obtain ⟨t,a,b,c⟩ := (ne.and (mem.and (lim.eventually li.eventually))).exists
  exact ⟨z t,fun i j b => Classical.byContradiction fun e => a i j e b,b,c⟩

theorem separated_sites (op : IsOpen Ω) (hx : ∀ i, x i ∈ Ω) (inj : Function.Injective x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∀ i, closedBall (x i) r ⊆ Ω) ∧
      Pairwise (fun i j => Disjoint (closedBall (x i) r) (closedBall (x j) r)) := by
  apply Eventually.and
  · rw [eventually_all]
    intro i
    obtain ⟨δ,hd,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (hx i))
    exact ((gt_mem_nhds hd : ∀ᶠ t in 𝓝 (0:ℝ), t < δ).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => (closedBall_subset_closedBall h.le).trans s
  suffices ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      Disjoint (closedBall (x i) r) (closedBall (x j) r) from
    this.mono fun _ e i j => e i j
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ ne => False.elim (ne e)
  have a := half_pos (dist_pos.mpr (inj.ne e))
  filter_upwards [(gt_mem_nhds a : ∀ᶠ t in 𝓝 (0:ℝ), t < dist (x i) (x j)/2).filter_mono
    nhdsWithin_le_nhds] with t h _
  refine Set.disjoint_left.mpr fun u b c => ?_
  have d := mem_closedBall.mp b
  have g := mem_closedBall.mp c
  rw [dist_comm] at d
  linarith [dist_triangle (x i) u (x j)]

end LieMemory
