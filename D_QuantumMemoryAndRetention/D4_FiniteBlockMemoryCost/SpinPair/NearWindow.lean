import SegmentSupport
import BandBound
import GroupScales

noncomputable section
namespace NearWindow

open Finset GroupSampling GroupDifference GroupWidth SegmentProjection SegmentSupport
open InnerProductSpace ContinuousLinearMap GroupScales
open scoped InnerProductSpace ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {m n p L : ℕ} {e f : ℤ → E}

def Comparison (p : ℕ) (e : ℤ → E) (A : Fin L → Fin m → E) : Prop :=
  ∀ (T : Finset ℤ) (w : Fin m → ℝ) (W : ℤ → ℝ) (a : ℝ),
    BandMass.covers m p T → (∀ i, 0 ≤ w i) → 0 ≤ a → (∀ x ∈ T, 0 ≤ W x) →
    (∀ (i : Fin m) (x : ℤ), |x - (i.val : ℤ)| < (p : ℤ) → w i ≤ a * W x) →
    (∑ i, (w i : ℂ) • (∑ j, rankOne ℂ (A j i) (A j i))) ≤
      (((((min m (2*p-1) : ℕ) : ℝ) * a) : ℝ) : ℂ) • BandMass.target T e W

variable [FiniteDimensional ℂ E]

theorem compare (he : Standard m p e) (A : Fin L → Fin m → E)
    (h : ∀ i, (∑ j, rankOne ℂ (A j i) (A j i)) ≤ (band p e i).starProjection) :
    Comparison p e A := by
  intro T w W a ct hw ha hW b
  exact BandMass.positions_bound (Y := fun i => ∑ j, rankOne ℂ (A j i) (A j i))
    he ct hw h ha hW b

variable [NeZero m] [NeZero n]
  {c d N ε β C k s : ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem joint_bound (hn : 1 ≤ N) (hc : 0 < c) (he : 0 < ε) (hb : 0 < β)
    (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hd : scaleStart c ε β C k s * Real.log (N+1) ≤ d)
    (left : Standard m ⌊ε*d⌋₊ e) (right : Standard n ⌊ε*d⌋₊ f)
    (mix : ∀ i j, 0 ≤ mixed R i j)
    (l : ∀ i, 0 < R i 0) (u : ∀ j, 0 < R 0 j)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (N^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/N))))
    (nz : ∀ (i : Fin m) (j : Fin n), ⟪weighted ⌊ε*d⌋₊ e i, weighted ⌊ε*d⌋₊ f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪weighted ⌊ε*d⌋₊ e i, weighted ⌊ε*d⌋₊ f j⟫_ℂ = (R i j : ℂ)) :
    let p := ⌊ε*d⌋₊
    let r := max (1/2) (R 0 0)
    let tail := C * (N+1)^k * Real.exp (-β*d)
    0 < p ∧ (ε/2)*d ≤ (p:ℝ) ∧ (p:ℝ) ≤ ε*d ∧
    gapFactor c * min 1 (d/N^((1:ℝ)/3)) ≤ 1-r ∧
    tail ≤ (1-r) * (N+1)^(-s) ∧ tail ≤ 1-r ∧ tail ≤ (N+1)^(-s) ∧
    ∃ (K L : ℕ) (A : Fin L → Fin m → E) (B : Fin L → Fin n → E),
      (K : ℝ) ≤ (8 + 64/(c^2*ε)) * (1+N/d^3) ∧ SideBound A r ∧ SideBound B r ∧
      (∀ i j, ∑ z, ⟪A z i,B z j⟫_ℂ = X i j) ∧
      (∀ z, imageWidth (A z) (B z) ≤ K) ∧
      (∀ z i, A z i ∈ band p e i) ∧ (∀ z j, B z j ∈ band p f j) ∧
      Comparison p e A ∧ Comparison p f B := by
  obtain ⟨pp, lo, up⟩ := scale_rounding hn he hd
  let : NeZero ⌊ε*d⌋₊ := ⟨pp.ne'⟩
  have d0 : 0 < d := zero_lt_one.trans_le (scale_initial hn he hd).1
  have n0 : 0 < N := zero_lt_one.trans_le hn
  obtain ⟨hmargin, widthBound, count, A, B, su, sv, cross, card, ma, mb, oa, ob⟩ :=
    simultaneous left right mix l u hc d0 n0 (half_pos he) lo
      (t := N ^ (-(2:ℝ)/3)) (by positivity) profile nz quo
  have margin := (scale_margin n0.le hc d0.le).trans hmargin
  obtain ⟨prod, dec, fit⟩ := scale_absorption hn hc he hb hC hs hd
  refine ⟨pp, lo, up, margin, prod.trans (mul_le_mul_of_nonneg_right margin (by positivity)),
    fit.trans margin, dec, _, count, A, B, scale_width widthBound, su, sv, cross, card, ma, mb,
    compare left A oa, compare right B ob⟩

end NearWindow
