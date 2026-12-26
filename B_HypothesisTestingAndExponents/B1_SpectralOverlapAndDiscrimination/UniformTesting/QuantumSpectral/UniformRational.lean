import QuantumSpectral.UniformWeights
import QuantumSpectral.SliceRootRates
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Countably many relative weights suffice for convergence and all direct rates. -/
namespace QuantumSpectral
open Matrix Filter Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Topology

variable {m : ℕ} {S R : Set (Space m)}
    (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
include ks kr ns nr hs hr

/-- The tested pairs of weights need only have a dense set of differences. -/
theorem dense_root_criterion {I : Type} {p q : I → ℝ}
    (dense : DenseRange (fun i => p i - q i)) :
    (∀ i, ∃ v : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss S R (p i) (q i) n)^(1/(n:ℝ))) atTop (𝓝 v)) ↔
    (∀ d r : ℝ, ∃ v : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 v)) := by
  refine ⟨fun h d r => ?_,fun h i => h _ _⟩
  let L := fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))
  have upper := rootBound_psd ks kr ns nr hs hr d r
  have lower : IsBoundedUnder (· ≥ ·) atTop L := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun n => Real.rpow_nonneg
      (blockLoss_nonneg_psd ks kr ns nr hs hr d r n) _)
  have eq : liminf L atTop = limsup L atTop := by
    refine (liminf_le_limsup upper lower).eq_or_lt.resolve_right ?_
    intro gap
    let g (x : ℝ) := Real.exp |d-r-x| * liminf L atTop
    have cg : Continuous g := by unfold g; fun_prop
    have g0 : g (d-r) < limsup L atTop := by
      dsimp only [g]
      rw [sub_self,abs_zero,Real.exp_zero,one_mul]
      exact gap
    have go : IsOpen {x : ℝ | g x < limsup L atTop} := isOpen_lt cg continuous_const
    obtain ⟨i,hi⟩ := dense.exists_mem_open go ⟨d-r,g0⟩
    obtain ⟨v,hv⟩ := h i
    let a := max (d-p i) (r-q i)
    let b := max (p i-d) (q i-r)
    have u : limsup L atTop ≤ Real.exp a * v := by
      have t := hv.const_mul (Real.exp a)
      rw [← t.limsup_eq]
      refine limsup_le_limsup ?_ lower.isCoboundedUnder_le t.isBoundedUnder_le
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact root_weights_bound ks kr ns nr hs hr (p i) (q i) d r n hn
    have l : v / Real.exp b ≤ liminf L atTop := by
      have t := hv.div_const (Real.exp b)
      rw [← t.liminf_eq]
      refine liminf_le_liminf ?_ t.isBoundedUnder_ge upper.isCoboundedUnder_ge
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      apply (div_le_iff₀' (Real.exp_pos b)).mpr
      exact root_weights_bound ks kr ns nr hs hr d r (p i) (q i) n hn
    have e : a+b = |d-r-(p i-q i)| := by
      unfold a b
      rcases le_total (d-p i) (r-q i) with h|h
      · rw [max_eq_right h,max_eq_left (by linarith : q i-r ≤ p i-d),
          abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_left h,max_eq_right (by linarith : p i-d ≤ q i-r),
          abs_of_nonneg (by linarith)]
        ring
    have w := u.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀'
      (Real.exp_pos b)).mp l) (Real.exp_pos a).le)
    rw [← mul_assoc,← Real.exp_add,e] at w
    exact w.not_gt hi
  exact ⟨_,tendsto_of_liminf_eq_limsup eq rfl upper lower⟩

theorem rational_root_criterion :
    (∀ q : ℚ, ∃ v : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss S R q 0 n)^(1/(n:ℝ))) atTop (𝓝 v)) ↔
    (∀ d r : ℝ, ∃ v : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 v)) := by
  apply dense_root_criterion ks kr ns nr hs hr (p := fun q : ℚ => (q:ℝ)) (q := fun _ => 0)
  simpa using (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q:ℝ)))

omit ks kr ns nr hs hr in
theorem rational_rates_iff {I J : Type} [Nonempty I] [Nonempty J]
    {X : I → Space m} {Y : J → Space m}
    (kx : IsCompact (range X)) (ky : IsCompact (range Y))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef) :
    (∀ r : ℝ, compactRate X Y false r = compactRate X Y true r) ↔
    (∀ q : ℚ, ∃ v : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss (range X) (range Y) q 0 n)^(1/(n:ℝ))) atTop (𝓝 v)) :=
  (all_rates_iff_all_roots kx ky hx hy).trans
    (rational_root_criterion kx ky (range_nonempty X) (range_nonempty Y)
      (forall_mem_range.mpr hx) (forall_mem_range.mpr hy)).symm

end QuantumSpectral

#print axioms QuantumSpectral.dense_root_criterion
#print axioms QuantumSpectral.rational_root_criterion
#print axioms QuantumSpectral.rational_rates_iff
