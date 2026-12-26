import OrdinarySeries
import PowerTrace
import ScalePolynomial
import PeakBound

noncomputable section
namespace SingleSign
open Polynomial Matrix QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

open JointGrid CongruentForms
variable {L : Type} [Fintype L] {v : L → ℝ} {g : Packet L → ℝ}
    {Z : Packet L} {A : ℕ → Packet L} {c : ℕ → ℂ}

structure RootValues (g : Packet L → ℝ) (Z : Packet L) (A : ℕ → Packet L)
    (c : ℕ → ℂ) (y : Z.D → ℝ) : Prop where
  pos : ∀ i, 0 < y i
  total : ∑ i, y i = g Z
  coeff : ∀ n, (∏ i, (1 + C (y i : ℂ) * X)).coeff n = (g (A n) : ℂ)
  moment : ∀ n : ℕ, ((diagonal (fun i => (y i : ℂ))) ^ (n+1)).trace =
    (g Z : ℂ)^(n+1)*c (n+1)

theorem ordinary_roots [Nonempty Z.D] (r : Ordinary v g) (e : EndRows Z A)
    (h : NewtonData (seriesOf g Z A) c) (hc : CycleValues c) :
    ∃ y : Z.D → ℝ, RootValues g Z A c y := by
  obtain ⟨x,hx⟩ := packet_parameters r e h hc
  have pos := r.pos Z ‹_›
  refine ⟨fun i => g Z * x i,fun i => mul_pos pos (hx.positive i),?_,?_,scaled_trace hx.moment (g Z)⟩
  · rw [← Finset.mul_sum,hx.total,mul_one]
  · intro n
    rw [product_scale_coeff,← hx.expansion,series_coeff r e,entries,
      mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pos.ne'))]

omit [Fintype L] in
theorem RootValues.unique {x y : Z.D → ℝ} {c' : ℕ → ℂ}
    (a : RootValues g Z A c x) (b : RootValues g Z A c' y) :
    ∃ e : Z.D ≃ Z.D, ∀ i, x i = y (e i) :=
  parameters_unique a.pos b.pos (by ext n; exact (a.coeff n).trans (b.coeff n).symm)

omit [Fintype L] in
theorem RootValues.estimate [Nonempty Z.D] {y : Z.D → ℝ} (a : RootValues g Z A c y) :
    0 < peak y ∧ peak y ≤ g Z ∧ g Z ≤ (Fintype.card Z.D : ℝ) * peak y := by
  have b := peak_bounds a.pos
  rw [a.total] at b
  exact ⟨peak_pos a.pos,b⟩

end SingleSign
#print axioms SingleSign.RootValues
#print axioms SingleSign.ordinary_roots
#print axioms SingleSign.RootValues.unique
#print axioms SingleSign.RootValues.estimate
