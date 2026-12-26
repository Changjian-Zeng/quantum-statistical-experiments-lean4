import JointInterior
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section
namespace JointAnchors
open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 900000

def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

theorem width_limit : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def profile (n : ℕ) (x : ℝ) : ContDiffBump x :=
  ⟨width n / 2, width n, half_pos (width_pos n), half_lt_self (width_pos n)⟩

def pulse (n : ℕ) (x : ℝ) : ℝ → ℝ := (profile n x).normed volume

theorem pulse_nonneg (n : ℕ) (x y : ℝ) : 0 ≤ pulse n x y :=
  (profile n x).nonneg_normed y

theorem pulse_smooth (n : ℕ) (x : ℝ) : ContDiff ℝ ∞ (pulse n x) :=
  (profile n x).contDiff_normed

theorem pulse_compact (n : ℕ) (x : ℝ) : HasCompactSupport (pulse n x) :=
  (profile n x).hasCompactSupport_normed

theorem pulse_mass (n : ℕ) (x : ℝ) : ∫ t, pulse n x t = 1 :=
  (profile n x).integral_normed

theorem pulse_integrable (n : ℕ) (x : ℝ) : Integrable (pulse n x) volume :=
  (profile n x).integrable_normed

theorem pulse_support (n : ℕ) (x : ℝ) :
    tsupport (pulse n x) = Metric.closedBall x (width n) :=
  (profile n x).tsupport_normed_eq

theorem pulse_shrinks (x : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, tsupport (pulse n x) ⊆ s := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [width_limit.eventually (gt_mem_nhds hr)] with n hn
  rw [pulse_support]
  exact (Metric.closedBall_subset_ball hn).trans sub

theorem apart {x y : ℝ} (h : x ≠ y) :
    ∀ᶠ n in atTop, Disjoint (tsupport (pulse n x)) (tsupport (pulse n y)) := by
  have t : Tendsto (fun n => width n + width n) atTop (𝓝 0) := by
    simpa only [zero_add] using width_limit.add width_limit
  filter_upwards [t.eventually (gt_mem_nhds (dist_pos.mpr h))] with n hn
  rw [pulse_support, pulse_support]
  exact Metric.closedBall_disjoint_closedBall hn

variable {κ : Type} [Fintype κ]

def Separated (x : κ → ℝ) (s : Set ℝ) (n : ℕ) : Prop :=
  (∀ i, Disjoint (tsupport (pulse n (x i))) s) ∧
  ∀ i j, i ≠ j → Disjoint (tsupport (pulse n (x i))) (tsupport (pulse n (x j)))

theorem eventually_separated {x : κ → ℝ} (hx : Function.Injective x)
    {s : Set ℝ} (hs : IsClosed s) (avoid : ∀ i, x i ∉ s) :
    ∀ᶠ n in atTop, Separated x s n := by
  have h₁ : ∀ᶠ n in atTop, ∀ i, Disjoint (tsupport (pulse n (x i))) s := by
    refine eventually_all.mpr fun i => ?_
    have h : sᶜ ∈ 𝓝 (x i) := hs.isOpen_compl.mem_nhds (avoid i)
    exact (pulse_shrinks _ h).mono fun _ hn => Set.disjoint_left.mpr fun _ a b => hn a b
  refine h₁.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  by_cases h : i = j
  · exact Eventually.of_forall fun _ e => (e h).elim
  exact (apart (hx.ne h)).mono fun _ hn _ => hn

def Allowed (x : κ → ℝ) (n : ℕ) (b : κ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ ∑ i, b i * pulse n (x i) t ∧ (∑ i, b i * pulse n (x i) t) < 1

theorem amplitude_box (x : κ → ℝ) {s : Set ℝ} {n : ℕ} (h : Separated x s n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ JointInterior.box κ δ, Allowed x n b := by
  let m (i : κ) := ∫ t, profile n (x i) t
  have hm (i : κ) : 0 < m i := (profile n (x i)).integral_pos
  have near : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, r < m i :=
    eventually_all.mpr fun i => gt_mem_nhds (hm i)
  obtain ⟨δ, hd, sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ, hd, ?_⟩
  intro b hb t
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hb i).1.le (pulse_nonneg _ _ _)), ?_⟩
  by_cases hit : ∃ i, pulse n (x i) t ≠ 0
  · obtain ⟨i, hi⟩ := hit
    have other (j : κ) (_ : j ∈ Finset.univ) (e : j ≠ i) :
        b j * pulse n (x j) t = 0 := by
      have z : pulse n (x j) t = 0 := by
        by_contra hj
        exact Set.disjoint_left.mp (h.2 j i e)
          (subset_tsupport (pulse n (x j)) hj) (subset_tsupport (pulse n (x i)) hi)
      rw [z, mul_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) other]
    have g : b i ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (hb i).1]
      exact (hb i).2
    have lt : b i < m i := sub g i
    change b i * (profile n (x i) t / m i) < 1
    rw [← mul_div_assoc, div_lt_one (hm i)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (hb i).1.le (profile n (x i)).le_one) lt
  push Not at hit
  simp [hit]

end JointAnchors