import GridCells
import NearWindow

noncomputable section
namespace RatioGrid
open NearWindow
open Finset GroupSampling GroupDifference GroupWidth SegmentProjection SegmentSupport
open InnerProductSpace ContinuousLinearMap GroupScales
open scoped InnerProductSpace ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {m n : ℕ} {e f : ℤ → E}

variable [FiniteDimensional ℂ E]

variable [NeZero m] [NeZero n]
  {c d N ε β C k s : ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

variable {D : Type} [Fintype D] {μ : D → ℝ}

theorem grid_joint_bound (hn : 1 ≤ N) (hc : 0 < c) (he : 0 < ε) (hb : 0 < β)
    (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hd : scaleStart c ε β C k s * Real.log (N+1) ≤ d)
    (left : Standard m ⌊ε*d⌋₊ e) (right : Standard n ⌊ε*d⌋₊ f)
    (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (grid : ∀ i j, Cell μ R i j d (⌊ε*d⌋₊ : ℝ) ε
      (c*d*Real.sqrt (N^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/N)))
    (nz : ∀ (i : Fin m) (j : Fin n), ⟪weighted ⌊ε*d⌋₊ e i, weighted ⌊ε*d⌋₊ f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪weighted ⌊ε*d⌋₊ e i, weighted ⌊ε*d⌋₊ f j⟫_ℂ = (R i j : ℂ)) :
    (∀ i j, 0 < R i j) ∧
    (∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (N^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/N)))) ∧
    (∀ i j, 0 < mixed R i j) ∧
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
  obtain ⟨pp, _, up⟩ := scale_rounding hn he hd
  have d0 : 0 < d := zero_lt_one.trans_le (scale_initial hn he hd).1
  have p0 : (0:ℝ) < (⌊ε*d⌋₊ : ℝ) := by exact_mod_cast pp
  obtain ⟨pos, decay, mix⟩ := grid_profile hw mass d0 p0 up
    (gap := fun i j => c*d*Real.sqrt (N^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/N)) grid
  exact ⟨pos, decay, mix, NearWindow.joint_bound hn hc he hb hC hs hd left right
    (fun i j => (mix i j).le) (fun i => pos i 0) (fun j => pos 0 j) decay nz quo⟩

end RatioGrid
