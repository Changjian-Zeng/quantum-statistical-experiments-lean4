import RatioGrid
import PairedDelivery

noncomputable section
namespace SpinGrouped
open Module GroupSampling GramPreparation NearWindow SegmentProjection SegmentSupport GroupScales
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1800000

variable {I J E : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def Realizes (w : I → ℝ) (s : J → ℝ) (X : I → J → ℂ)
    (k : ℕ) (r : ℝ) (U V : E →L[ℂ] E) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (A : D → I → E) (B : D → J → E),
    SideBound A r ∧ SideBound B r ∧
    (∀ i j, ∑ z, ⟪A z i,B z j⟫_ℂ = X i j) ∧
    (∀ z, imageWidth (A z) (B z) ≤ k) ∧ columnOutput A w ≤ U ∧ columnOutput B s ≤ V

variable {m n p : ℕ} {e f : ℤ → E} {w : Fin m → ℝ} {s : Fin n → ℝ}
    {U V : E →L[ℂ] E}

def BandBound (p : ℕ) (e : ℤ → E) (w : Fin m → ℝ) (U : E →L[ℂ] E) : Prop :=
  ∃ (T : Finset ℤ) (W : ℤ → ℝ) (a : ℝ),
    BandMass.covers m p T ∧ 0 ≤ a ∧ (∀ x ∈ T, 0 ≤ W x) ∧
    (∀ (i : Fin m) (x : ℤ), |x - (i.val : ℤ)| < (p : ℤ) → w i ≤ a * W x) ∧
    (((((min m (2*p-1) : ℕ) : ℝ) * a) : ℝ) : ℂ) • BandMass.target T e W ≤ U

theorem BandBound.output {L : ℕ} {A : Fin L → Fin m → E}
    (h : BandBound p e w U) (hw : ∀ i, 0 ≤ w i) (hc : Comparison p e A) :
    columnOutput A w ≤ U := by
  obtain ⟨T,W,a,co,ha,hW,le,up⟩ := h
  exact (hc T w W a co hw ha hW le).trans up

def width (c ε N d : ℝ) := ⌊(8 + 64/(c^2*ε)) * (1+N/d^3)⌋₊

theorem width_bound {c ε N d : ℝ} (hc : 0 < c) (he : 0 < ε) (hn : 1 ≤ N)
    (hd : 0 < d) :
    ((max 2 (width c ε N d) : ℕ) : ℝ) ≤ (8 + 64/(c^2*ε)) * (1+N/d^3) := by
  have h₁ : 2 ≤ 8 + 64/(c^2*ε) := by
    have : 0 < 64/(c^2*ε) := by positivity
    linarith
  have h₂ : 1 ≤ 1+N/d^3 := by
    have : 0 < N := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have h := mul_le_mul h₁ h₂ zero_le_one (by linarith)
  rw [mul_one] at h
  rw [Nat.cast_max,Nat.cast_ofNat]
  exact max_le h (Nat.floor_le (by linarith))

variable [NeZero m] [NeZero n]
  {c d N ε β C k t : ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}
  {D : Type} [Fintype D] {μ : D → ℝ}

theorem grid_response (hn : 1 ≤ N) (hc : 0 < c) (he : 0 < ε) (hb : 0 < β)
    (hC : 0 ≤ C) (hs : 0 ≤ t)
    (hd : scaleStart c ε β C k t * Real.log (N+1) ≤ d)
    (left : Standard m ⌊ε*d⌋₊ e) (right : Standard n ⌊ε*d⌋₊ f)
    (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (grid : ∀ i j, RatioGrid.Cell μ R i j d (⌊ε*d⌋₊ : ℝ) ε
      (c*d*Real.sqrt (N^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/N)))
    (nz : ∀ (i : Fin m) (j : Fin n), ⟪weighted ⌊ε*d⌋₊ e i, weighted ⌊ε*d⌋₊ f j⟫_ℂ ≠ 0)
    (quo : ∀ i j, X i j / ⟪weighted ⌊ε*d⌋₊ e i, weighted ⌊ε*d⌋₊ f j⟫_ℂ = (R i j : ℂ))
    (w0 : ∀ i, 0 ≤ w i) (s0 : ∀ j, 0 ≤ s j)
    (bl : BandBound ⌊ε*d⌋₊ e w U) (br : BandBound ⌊ε*d⌋₊ f s V) :
    Realizes w s X (width c ε N d) (1 - C * (N+1)^k * Real.exp (-β*d)) U V := by
  obtain ⟨_,_,_,_,_,_,_,_,gap,_,K,L,A,B,bnd,ha,hb',cr,rk,_,_,le,ri⟩ :=
    RatioGrid.grid_joint_bound hn hc he hb hC hs hd left right hw mass grid nz quo
  have h : max (1/2) (R 0 0) ≤ 1 - C * (N+1)^k * Real.exp (-β*d) := by linarith
  refine ⟨Fin L,inferInstance,A,B,fun x => (ha x).trans ?_,fun y => (hb' y).trans ?_,
    cr,fun z => (rk z).trans (Nat.le_floor bnd),bl.output w0 le,br.output s0 ri⟩
  · exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SpinGrouped
