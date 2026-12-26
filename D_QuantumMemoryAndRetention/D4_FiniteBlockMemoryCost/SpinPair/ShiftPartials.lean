import ShiftLine

noncomputable section
namespace RatioSegment

structure Partials (L F G H : Field3) (h x y : ℝ) : Prop where
  dx : HasDerivAt (fun r => L h r y) (F h x y) x
  dy : HasDerivAt (L h x) (G h x y) y
  dxy : HasDerivAt (F h x) (H h x y) y

theorem shifted_deriv {f g : ℝ → ℝ} {x u a b : ℝ}
    (target : HasDerivAt f b (x+u)) (source : HasDerivAt g a x) :
    HasDerivAt (fun r => f (r+u) - g r) (b-a) x := by
  have inner : HasDerivAt (fun t => t+u) 1 x := (hasDerivAt_id' x).add_const u
  have e := target.comp x inner
  rw [mul_one] at e
  exact e.sub source

variable {D : Type} {L F G H : Field3} {h k x y : ℝ} {u v : D → ℝ}

theorem shift_partials (i : D) (source : Partials L F G H h x y)
    (target : Partials L F G H k (x+u i) (y+v i)) :
    HasDerivAt (fun t => shift L h k u v i t y) (shift F h k u v i x y) x ∧
    HasDerivAt (shift L h k u v i x) (shift G h k u v i x y) y ∧
    HasDerivAt (shift F h k u v i x) (shift H h k u v i x y) y :=
  ⟨shifted_deriv target.dx source.dx,shifted_deriv target.dy source.dy,
    shifted_deriv target.dxy source.dxy⟩

end RatioSegment
