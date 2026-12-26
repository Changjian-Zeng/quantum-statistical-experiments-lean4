import Mathlib

noncomputable section
namespace GaussianRange
open Set Filter Topology
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def StrictNegative (f : C(X,ℝ)) := ∀ x, f x < 0

def Mixture {I : Type} (v : I → C(X,ℝ)) : Prop :=
  ∃ (s : Finset I) (w : I → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
    ∀ x, ∑ i ∈ s, w i * v i x < 0

theorem separation {I : Type} [Nonempty I] (v : I → C(X,ℝ)) (h : ¬ Mixture v) :
    ∃ L : C(X,ℝ) →L[ℝ] ℝ, (∀ f : C(X,ℝ), StrictNegative f → L f < 0) ∧
      ∀ i, 0 ≤ L (v i) := by
  classical
  let S : Set C(X,ℝ) := {f | StrictNegative f}
  have o : IsOpen S := by
    convert (ContinuousMap.isOpen_setOfPred_mapsTo (X:=X) isCompact_univ
      (isOpen_Iio (a:=(0:ℝ)))) using 1
    ext f
    simp [S,StrictNegative,MapsTo]
  have cv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab x
    change a * f x + b * g x < 0
    have e := hf x
    have d := hg x
    have m := mul_nonpos_of_nonneg_of_nonpos ha e.le
    have n := mul_nonpos_of_nonneg_of_nonpos hb d.le
    rcases ha.eq_or_lt with rfl|p
    · exact add_neg_of_nonpos_of_neg m (mul_neg_of_pos_of_neg (by linarith) d)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg p e) n
  have sep : Disjoint S (convexHull ℝ (range v)) := by
    rw [convexHull_range_eq_exists_affineCombination]
    apply Set.disjoint_left.mpr
    rintro f hf ⟨s,w,hw,hs,rfl⟩
    apply h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hf
    exact ⟨s,w,hw,hs,fun x => by simpa [ContinuousMap.sum_apply] using hf x⟩
  obtain ⟨L,u,bound,above⟩ := geometric_hahn_banach_open cv o (convex_convexHull ℝ _) sep
  have below : 0 ≤ u := by
    have t : Tendsto (fun r : ℝ => L (r • (-1 : C(X,ℝ)))) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous (fun r : ℝ => L (r • (-1 : C(X,ℝ)))) := by fun_prop
      simpa only [zero_smul,map_zero] using
        (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    apply le_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (bound _ (show r • (-1 : C(X,ℝ)) ∈ S from fun x => by
      change 0 < r at hr
      simp [hr])).le
  have right (i : I) : u ≤ L (v i) :=
    above _ (subset_convexHull ℝ _ (mem_range_self _))
  refine ⟨L,?_,fun i => below.trans (right i)⟩
  intro f hf
  have notpos (g : C(X,ℝ)) (hg : StrictNegative g) : L g ≤ 0 := by
    by_contra! pos
    obtain ⟨r,hr,hh⟩ := exists_gt (max (0:ℝ) (u / L g)) |>.imp fun _ m => max_lt_iff.mp m
    have e := bound (r • g) (fun x => mul_neg_of_pos_of_neg hr (hg x))
    rw [map_smul,smul_eq_mul] at e
    exact e.not_ge ((div_lt_iff₀ pos).mp hh).le
  have e := bound f hf
  by_contra! bad
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have ne : L ≠ 0 := by
    intro z
    have a := right i
    simp [z] at a e
    linarith
  have all (g : C(X,ℝ)) : L g ≤ 0 := by
    have t : ∀ᶠ r : ℝ in 𝓝[>] 0, f+r • g ∈ S :=
      (show Continuous (fun r : ℝ => f+r • g) by fun_prop).continuousWithinAt
        (o.mem_nhds (by simpa [S] using hf))
    obtain ⟨r,hr,hg⟩ := (t.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
    have b := notpos _ hr
    rw [map_add,map_smul,smul_eq_mul] at b
    exact nonpos_of_mul_nonpos_right (by linarith) hg
  apply ne
  ext g
  exact le_antisymm (all g) (neg_nonpos.mp (by simpa using all (-g)))

end GaussianRange
