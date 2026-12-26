import Mathlib

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

open scoped ENNReal

structure System (X : Type*) where
  unit : X
  ref : X
  prod : X → X → X
  pow : X → ℕ → X
  step : X → X → Prop
  drop : ∀ x, step x unit
  prepare : ∀ x, ∃ n, step (pow ref n) x
  erase : ∀ x, step (prod x ref) ref
  attach : ∀ x y, step x y → step (prod x ref) (prod y ref)
  repeatStep : ∀ x y, step x y → step (pow x 1) (pow y 1)

variable {X : Type*} (S : System X)

structure Additive (f : X → ℝ) : Prop where
  unit : f S.unit = 0
  prod : ∀ x y, f (S.prod x y) = f x + f y
  pow : ∀ x n, f (S.pow x n) = n * f x

structure Divergence (f : X → ℝ) : Prop extends Additive S f where
  mono : ∀ x y, S.step x y → f y ≤ f x

def rate (x y : X) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (m : ℕ) (_ : S.step (S.pow x n) (S.pow y m)),
    ENNReal.ofReal ((m : ℝ) / n)

structure Tests (P : Set (X → ℝ)) : Prop where
  add : ∀ f ∈ P, Additive S f
  pos : ∀ f ∈ P, 0 < f S.ref
  formula : ∀ x y, rate S (S.prod x S.ref) y =
    ⨅ (f : X → ℝ) (_ : f ∈ P) (_ : 0 < f y),
      ENNReal.ofReal (f (S.prod x S.ref) / f y)

variable {S} {P : Set (X → ℝ)} {f : X → ℝ}

theorem Divergence.nonneg (d : Divergence S f) (x : X) : 0 ≤ f x :=
  d.unit ▸ d.mono x _ (S.drop x)

theorem step_rate {x y} (h : S.step x y) : 1 ≤ rate S x y := by
  have e : ENNReal.ofReal ((↑(1 : ℕ) : ℝ) / ↑(1 : ℕ)) ≤ rate S x y := by
    unfold rate
    exact le_iSup_of_le 1 (le_iSup_of_le (by decide : 0 < (1 : ℕ))
      (le_iSup_of_le 1 (le_iSup_of_le (S.repeatStep x y h) le_rfl)))
  simpa using e

theorem Tests.control (h : Tests S P) (hf : f ∈ P) (x y)
    (hs : S.step (S.prod x S.ref) y) (hy : 0 < f y) : f y ≤ f (S.prod x S.ref) := by
  have e := step_rate hs
  rw [h.formula] at e
  have a : 1 ≤ ENNReal.ofReal (f (S.prod x S.ref) / f y) :=
    e.trans (iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hy le_rfl)))
  rw [ENNReal.one_le_ofReal,
    le_div_iff₀ hy, one_mul] at a
  exact a

theorem Tests.divergence (h : Tests S P) (hf : f ∈ P) : Divergence S f := by
  have a := h.add f hf
  have pos := h.pos f hf
  refine ⟨a, fun x y hs => ?_⟩
  have b := h.control hf y _ (S.erase y) pos
  have c := h.control hf x _ (S.attach x y hs) (pos.trans_le b)
  rw [a.prod, a.prod] at c
  exact le_of_add_le_add_right c

theorem Divergence.bound (d : Divergence S f) (x y) (hy : 0 < f y) :
    rate S x y ≤ ENNReal.ofReal (f x / f y) := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun m => iSup_le fun hs => ?_
  apply ENNReal.ofReal_le_ofReal
  have e := d.mono _ _ hs
  rw [d.pow,d.pow] at e
  rw [div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n) hy,mul_comm (f x)]
  exact e

def normalize (S : System X) (g : X → ℝ) (x : X) := g x / g S.ref

theorem Divergence.normed (d : Divergence S f) (h : 0 < f S.ref) :
    Divergence S (normalize S f) := by
  refine ⟨⟨by simp [normalize,d.unit], ?_, ?_⟩, fun x y e => div_le_div_of_nonneg_right
    (d.mono x y e) h.le⟩
  · simp [normalize,d.prod,add_div]
  · simp [normalize,d.pow,mul_div_assoc]

def spectrum (S : System X) (P : Set (X → ℝ)) := closure (normalize S '' P)

theorem Tests.compare (h : Tests S P) (d : Divergence S f) (x y)
    (hxy : ∀ k ∈ spectrum S P, k y ≤ k x) : f y ≤ f x := by
  by_contra! lt
  have hp : 0 < f (S.prod y S.ref) := by
    rw [d.prod]; exact add_pos_of_pos_of_nonneg ((d.nonneg x).trans_lt lt) (d.nonneg _)
  have lb : 1 ≤ rate S (S.prod x S.ref) (S.prod y S.ref) := by
    rw [h.formula]
    refine le_iInf fun g => le_iInf fun hg => le_iInf fun hy => ?_
    have e := hxy _ (subset_closure (mem_image_of_mem (normalize S) hg))
    simp only [normalize, div_le_div_iff_of_pos_right (h.pos _ hg)] at e
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hy,one_mul,(h.add g hg).prod,(h.add g hg).prod]
    exact add_le_add_left e _
  have e := lb.trans (d.bound _ _ hp)
  rw [ENNReal.one_le_ofReal,
    le_div_iff₀ hp,one_mul,d.prod,d.prod] at e
  linarith

end DivergenceBarycenter
