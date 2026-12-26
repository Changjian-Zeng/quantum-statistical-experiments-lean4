import TiltPartials
import TiltOscillation

noncomputable section
namespace RatioAverage
open Finset Real

variable {D : Type} [Fintype D]

def slice (L : D → ℝ → ℝ → ℝ) (x y : ℝ) (i : D) := L i x y

def ratio (μ : D → ℝ) (L : D → ℝ → ℝ → ℝ) (x y : ℝ) :=
  (partition μ (slice L x y))⁻¹

def first (μ : D → ℝ) (L F : D → ℝ → ℝ → ℝ) (x y : ℝ) :=
  ratio μ L x y * -mean μ (slice L x y) (slice F x y)

def mixedRate (μ : D → ℝ) (L F G H : D → ℝ → ℝ → ℝ) (x y : ℝ) :=
  mean μ (slice L x y) (slice F x y) * mean μ (slice L x y) (slice G x y) -
    covariance μ (slice L x y) (slice F x y) (slice G x y) -
    mean μ (slice L x y) (slice H x y)

def cross (μ : D → ℝ) (L F G H : D → ℝ → ℝ → ℝ) (x y : ℝ) :=
  ratio μ L x y * mixedRate μ L F G H x y

variable {μ : D → ℝ} {L F G H : D → ℝ → ℝ → ℝ} {x y : ℝ}

theorem ratio_pos (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (L : D → ℝ → ℝ → ℝ) (x y : ℝ) : 0 < ratio μ L x y :=
  inv_pos.mpr (partition_pos hw hp _)

theorem first_div (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (L F : D → ℝ → ℝ → ℝ) (x y : ℝ) :
    first μ L F x y / ratio μ L x y = -mean μ (slice L x y) (slice F x y) := by
  rw [first,mul_div_cancel_left₀ _ (ratio_pos hw hp L x y).ne']

theorem cross_div (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (L F G H : D → ℝ → ℝ → ℝ) (x y : ℝ) :
    cross μ L F G H x y / ratio μ L x y = mixedRate μ L F G H x y := by
  rw [cross,mul_div_cancel_left₀ _ (ratio_pos hw hp L x y).ne']

theorem ratio_dx (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hx : ∀ i, HasDerivAt (fun s => L i s y) (F i x y) x) :
    HasDerivAt (fun s => ratio μ L s y) (first μ L F x y) x :=
  inverse_deriv (l := fun i s => L i s y) (g := slice F x y) hw hp hx

theorem ratio_dy (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hy : ∀ i, HasDerivAt (L i x) (G i x y) y) :
    HasDerivAt (ratio μ L x) (first μ L G x y) y :=
  inverse_deriv (l := fun i => L i x) (g := slice G x y) hw hp hy

theorem ratio_dxy (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hy : ∀ i, HasDerivAt (L i x) (G i x y) y)
    (hxy : ∀ i, HasDerivAt (F i x) (H i x y) y) :
    HasDerivAt (first μ L F x) (cross μ L F G H x y) y := by
  have m : HasDerivAt (fun s => mean μ (slice L x s) (slice F x s))
      (covariance μ (slice L x y) (slice F x y) (slice G x y) +
        mean μ (slice L x y) (slice H x y)) y :=
    mean_deriv (l := fun i => L i x) (v := fun i => F i x)
      (g := slice G x y) (h := slice H x y) hw hp hy hxy
  have p := (ratio_dy (G := G) hw hp hy).fun_mul m.neg
  convert p using 1
  · rfl
  simp only [Pi.neg_apply,cross,mixedRate,first]
  ring

theorem ratio_derivatives (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hx : ∀ i, HasDerivAt (fun s => L i s y) (F i x y) x)
    (hy : ∀ i, HasDerivAt (L i x) (G i x y) y)
    (hxy : ∀ i, HasDerivAt (F i x) (H i x y) y) :
    HasDerivAt (fun s => ratio μ L s y) (first μ L F x y) x ∧
    HasDerivAt (ratio μ L x) (first μ L G x y) y ∧
    HasDerivAt (first μ L F x) (cross μ L F G H x y) y :=
  ⟨ratio_dx hw hp hx,ratio_dy hw hp hy,ratio_dxy hw hp hy hxy⟩

end RatioAverage
