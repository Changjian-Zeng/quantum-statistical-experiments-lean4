import AnchorSourceCosts
import AnchorSourceData
import AnchorSourceReadLift
import AnchorCompletion
import AnchorBoundReserve

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

open scoped NNReal
open Filter Topology
universe v
variable {B : Type v} [CommSemiring B] [Algebra ℝ≥0 B] {μ : B →+* ℝ}
    {R : B → B → Prop} {u : ℝ → B} {x y : B} {t r : ℝ}

structure AnchorSystem (μ : B →+* ℝ) (R : B → B → Prop) (u : ℝ → B) : Prop where
  ord : SourceOrder R u
  scale : ∀ (c : ℝ≥0) (x : B), μ (c • x) = (c:ℝ) * μ x
  unit : ∀ t, μ (u t) = 1
  preserve : ∀ {x y}, R x y → μ x = μ y
  pos : ∀ x, x ≠ 0 → 0 < μ x
  box : ∀ x, μ x = 1 → SourceBox R u x
  trace : ∃ g : B →+ ℝ, (∀ x y, R x y → g x ≤ g y) ∧ g 1 < g (u 1)

theorem source_frame (h : AnchorSystem μ R u) :
    ∃ (A : Type v) (_ : CommRing A) (_ : Algebra ℝ A) (f : B →+* A) (ν : A →ₐ[ℝ] ℝ),
      SourceFrame ν f R u ∧ ∀ x, ν (f x) = μ x := by
  obtain ⟨A,ringA,algA,f,ν,cancel,span,scale,eq⟩ := completion_anchor μ h.scale
  refine ⟨A,ringA,algA,f,ν,⟨h.ord,cancel,span,scale,?_,?_,?_,h.trace⟩,eq⟩
  · intro t
    rw [eq,h.unit]
  · intro x y p
    rw [eq,eq,h.preserve p]
  · intro x ne
    have hx := h.pos x ne
    refine ⟨((μ x)⁻¹).toNNReal,?_,h.box _ ?_⟩
    · exact Real.toNNReal_pos.mpr (inv_pos.mpr hx)
    · rw [h.scale,Real.coe_toNNReal _ (inv_pos.mpr hx).le,inv_mul_cancel₀ hx.ne']

theorem source_strict (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1)
    (hr : r ∈ upperBounds (sourceSlopes μ R u x y)) (lt : r < t) :
    ∀ᶠ n : ℕ in atTop, R (x^n) (u ((n:ℝ)*t) * y^n) := by
  obtain ⟨A,ringA,algA,f,ν,d,eq⟩ := source_frame h
  rw [← source_eq d eq] at hr
  exact source_above d (h.box x nx) (h.box y ny) hr lt

theorem source_lower (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1)
    {n : ℕ} (ht : t ∈ sourcePowers R u x y n) (hr : r ∈ sourceSlopes μ R u x y) :
    (n:ℝ) * r ≤ t := by
  obtain ⟨A,ringA,algA,f,ν,d,eq⟩ := source_frame h
  rw [← source_eq d eq] at hr
  exact power_lower (source_data d) ⟨x,rfl⟩ ⟨y,rfl⟩ ((eq x).trans nx) ((eq y).trans ny)
    (source_power_sub d n ht) hr

theorem source_ne (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1) (n : ℕ) :
    (sourcePowers R u x y n).Nonempty := by
  obtain ⟨A,ringA,algA,f,ν,d,_⟩ := source_frame h
  have hx := h.box x nx
  have hy := h.box y ny
  let a := source_data d
  apply (source_power_nonempty d hx hy n).mpr
  exact power_feasible a.base a.cone a.shift a.scalar ⟨x,rfl⟩ ⟨y,rfl⟩
    (source_boxes d hx) (source_boxes d hy) n

theorem source_max (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1) :
    ∃ r, IsGreatest (sourceSlopes μ R u x y) r ∧ IsGLB (sourceAux R u x y) r := by
  obtain ⟨A,ringA,algA,f,ν,d,eq⟩ := source_frame h
  rw [← source_eq d eq]
  obtain ⟨r,g,l⟩ := sharp_aux (source_data d) ⟨x,rfl⟩ ⟨y,rfl⟩ ((eq x).trans nx) ((eq y).trans ny)
  exact ⟨r,g,(source_aux_glb d (h.box x nx) (h.box y ny)).mpr l⟩

end AnchorRates
#print axioms AnchorRates.AnchorSystem
#print axioms AnchorRates.source_frame
#print axioms AnchorRates.source_strict
#print axioms AnchorRates.source_lower
#print axioms AnchorRates.source_ne
#print axioms AnchorRates.source_max

