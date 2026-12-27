import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace JointInterior

open Set Filter
open scoped Topology NNReal

def box (ι : Type) (r : ℝ) : Set (ι → ℝ) := {x | ∀ i, 0 < x i ∧ x i < r}

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem box_open (r : ℝ) : IsOpen (box ι r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  show ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i ∧ y i < r
  refine Filter.eventually_all.mpr fun i => ?_
  have h : Continuous (fun z : ι → ℝ => z i) := continuous_apply i
  exact (h.tendsto x) (Ioo_mem_nhds (hx i).1 (hx i).2)

omit [Fintype ι] in
theorem box_nonempty {r : ℝ} (h : 0 < r) : (box ι r).Nonempty :=
  ⟨fun _ => r / 2, fun _ => ⟨half_pos h, half_lt_self h⟩⟩

omit [Fintype ι] in
theorem box_mono {r s : ℝ} (h : r ≤ s) : box ι r ⊆ box ι s :=
  fun _ hx i => ⟨(hx i).1, lt_of_lt_of_le (hx i).2 h⟩

theorem box_ball {r : ℝ} (hr : 0 < r) : box ι r ⊆ Metric.ball 0 r := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (hx i).1]
  exact (hx i).2

variable [CompleteSpace E] {f : (ι → ℝ) → E} {L : (ι → ℝ) →L[ℝ] E}

theorem open_near_origin (hf : HasStrictFDerivAt f L 0) (hs : Function.Surjective L) :
    ∃ r : ℝ, 0 < r ∧ ∀ U ⊆ Metric.ball (0 : ι → ℝ) r, IsOpen U → IsOpen (f '' U) := by
  have h : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let R := L.nonlinearRightInverseOfSurjective h
  have p : 0 < R.nnNorm := L.nonlinearRightInverseOfSurjective_nnNorm_pos h
  obtain ⟨s, h0, approx⟩ :=
    hf.approximates_deriv_on_nhds (Or.inr (half_pos (inv_pos.mpr p)))
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h0
  refine ⟨r, hr, ?_⟩
  intro U hu ho
  exact (approx.mono_set (hu.trans sub)).open_image R ho
    (Or.inr (NNReal.half_lt_self (by simp [p.ne'])))

theorem small_positive_image (hf : ContDiffAt ℝ 1 f 0)
    (hs : Function.Surjective (fderiv ℝ f 0)) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ IsOpen (f '' box ι r) ∧ (f '' box ι r).Nonempty := by
  obtain ⟨s, hp, h⟩ := open_near_origin (hf.hasStrictFDerivAt_fderiv one_ne_zero) hs
  let r := min s (δ / 2)
  have hr : 0 < r := lt_min hp (half_pos hd)
  refine ⟨r, hr, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd),
    h _ ?_ (box_open _), (box_nonempty hr).image f⟩
  exact (box_mono (min_le_left _ _)).trans (box_ball hp)

theorem positive_patch (hf : ContDiffAt ℝ 1 f 0)
    (hs : Function.Surjective (fderiv ℝ f 0)) {δ : ℝ} (hd : 0 < δ)
    {P : E → Prop} (good : ∀ x ∈ box ι δ, P (f x)) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ f '' box ι δ ∧ ∀ y ∈ U, P y := by
  obtain ⟨r, _, hr, ho, ne⟩ := small_positive_image hf hs hd
  refine ⟨_, ho, ne, image_mono (box_mono hr.le), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact good x (box_mono hr.le hx)

end JointInterior