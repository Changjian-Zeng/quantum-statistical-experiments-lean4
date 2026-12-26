import RatioScales
import RatioCorners
import RatioSquare

noncomputable section
namespace RatioPanel
open Finset Real Set RatioAverage

variable {D : Type} [Fintype D]
  {μ : D → ℝ} {L F G H : D → ℝ → ℝ → ℝ} {x y k r δ a b s : ℝ}

def Vertex (μ : D → ℝ) (L : D → ℝ → ℝ → ℝ) (δ x y k r : ℝ) : Prop :=
  ∃ (A α : ℝ) (B : D → ℝ), 0 < A ∧ |log A - α| ≤ δ ∧
    (∀ i, 0 < μ i → 0 < B i) ∧
    (∀ i, 0 < μ i → |log (B i) - (L i x y + α)| ≤ δ) ∧
    (∀ i, 0 < μ i → k + 2*δ ≤ L i x y) ∧ r = A / (∑ i, μ i * B i)

theorem exact_value (hw : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1) (hd : δ ≤ 1/4)
    (h : Vertex μ L δ x y k r) :
    0 < r ∧ r ≤ exp (-k) ∧ |r - ratio μ L x y| ≤ 4*δ * ratio μ L x y := by
  obtain ⟨A,α,B,ha,ea,hb,eb,gap,rfl⟩ := h
  have g : ∀ i, 0 < μ i → k + 2*δ ≤ (L i x y + α) - α := by
    simpa only [add_sub_cancel_right] using gap
  simpa only [ratio,partition,RatioAverage.slice,add_sub_cancel_right] using
    RatioCorners.vertex (β := fun i => L i x y + α) hw mass ha ea hb eb hd g

def Smooth (μ : D → ℝ) (L F G H : D → ℝ → ℝ → ℝ) (a b s : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    (∀ i, HasDerivAt (fun t => L i t y) (F i x y) x) ∧
    (∀ i, HasDerivAt (L i x) (G i x y) y) ∧
    (∀ i, HasDerivAt (F i x) (H i x y) y) ∧
    (∀ i, 0 < μ i → a ≤ -F i x y ∧ -F i x y ≤ b) ∧
    (∀ i, 0 < μ i → a ≤ -G i x y ∧ -G i x y ≤ b) ∧
    (∀ i, 0 < μ i → s ≤ -H i x y) ∧
    (∀ i j, 0 < μ i → 0 < μ j → |F i x y - F j x y| ≤ a) ∧
    (∀ i j, 0 < μ i → 0 < μ j → |G i x y - G j x y| ≤ a)

theorem regular (hw : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (ha : 0 ≤ a) (h : Smooth μ L F G H a b s) :
    RatioSquare.Control (ratio μ L) (first μ L F) (first μ L G) (cross μ L F G H)
      a b (a^2/2+s) := by
  intro x hx y hy
  obtain ⟨dx,dy,dz,l,m,n,r,t⟩ := h x hx y hy
  exact RatioBounds.ratio_bounds_supported hw (by rw [mass]; exact one_pos) ha
    le_rfl dx dy dz l m n r t

theorem robust (hw : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hd : 0 ≤ δ) (small : δ ≤ 1/4) (hb : 0 ≤ b) (step : b ≤ 1/4)
    (tx : 16 * δ < a) (tz : 32 * δ < a^2/2+s)
    (h : Smooth μ L F G H a b s)
    {u v w z : ℝ} (hu : Vertex μ L δ 1 1 k u)
    (hv : |v - ratio μ L 0 1| ≤ 4*δ * ratio μ L 0 1)
    (ht : |w - ratio μ L 1 0| ≤ 4*δ * ratio μ L 1 0)
    (hz : |z - ratio μ L 0 0| ≤ 4*δ * ratio μ L 0 0) :
    0 < u ∧ u ≤ exp (-k) ∧ v < u ∧ w < u ∧ 0 < u-v-w+z := by
  obtain ⟨p,q,r⟩ := exact_value hw mass small hu
  have ctl := regular hw mass (by linarith) h
  exact ⟨p,q, RatioSquare.corners ctl (ε := 4*δ) (by positivity) hb step
    (by linarith) (by linarith) r hv ht hz⟩

theorem rectangle (hw : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hd : 0 ≤ δ) (small : δ ≤ 1/4) (hb : 0 ≤ b) (step : b ≤ 1/4)
    (tx : 16 * δ < a) (tz : 32 * δ < a^2/2+s)
    (h : Smooth μ L F G H a b s)
    {u v w z kx ky kz : ℝ}
    (hu : Vertex μ L δ 1 1 k u) (hv : Vertex μ L δ 0 1 kx v)
    (ht : Vertex μ L δ 1 0 ky w) (hz : Vertex μ L δ 0 0 kz z) :
    0 < u ∧ u ≤ exp (-k) ∧ v < u ∧ w < u ∧ 0 < u-v-w+z :=
  robust hw mass hd small hb step tx tz h hu (exact_value hw mass small hv).2.2
    (exact_value hw mass small ht).2.2 (exact_value hw mass small hz).2.2

theorem thresholds {N C c d : ℝ} (hn : 1 ≤ N) (hc : 0 < c) (hC : 0 ≤ C) (hd : 1 ≤ d)
    (large : 32*C < c*N) (edge : c*d/N^2 ≤ a) (cross : c*d/N^2 ≤ a^2/2+s) :
    16*(C/N^3) < a ∧ 32*(C/N^3) < a^2/2+s := by
  have n : 0 < N := by linarith
  have h : 32*(C/N^3) < c*d/N^2 := by
    have j : 32*C < c*d*N := by
      apply large.trans_le
      rw [mul_right_comm c d N]
      exact le_mul_of_one_le_right (by positivity) hd
    field_simp
    linarith only [j]
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (h.trans_le edge),
    h.trans_le cross⟩

end RatioPanel
