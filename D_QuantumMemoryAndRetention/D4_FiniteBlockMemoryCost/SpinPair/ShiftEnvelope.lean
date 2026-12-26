import ShiftPartials

noncomputable section
namespace RatioSegment

variable {D : Type}

structure SegmentData (L F G H : Field3) (h k : ℝ) (u v : D → ℝ)
    (x y d p ρ κ ξ α β σ τ K : ℝ) : Prop where
  value : ∀ i, RateRange (along L h k u v i x y d) d (κ*ρ) (ξ*ρ)
  dx : ∀ i, RateRange (along F h k u v i x y d) d (-(β/(h*ρ))) (-(α/(h*ρ)))
  dy : ∀ i, RateRange (along G h k u v i x y d) d (-(β/(h*ρ))) (-(α/(h*ρ)))
  dxy : ∀ i, RateRange (along H h k u v i x y d) d (-(τ/(h^2*ρ^3))) (-(σ/(h^2*ρ^3)))
  acrossX : ∀ i j, RateRange (betweenShifts F k u v i j x y p) p (-(K/(h*ρ))) (K/(h*ρ))
  acrossY : ∀ i j, RateRange (betweenShifts G k u v i j x y p) p (-(K/(h*ρ))) (K/(h*ρ))

variable {L F G H : Field3} {h k : ℝ} {u v : D → ℝ} {x y d p ρ κ ξ α β σ τ K : ℝ}

theorem segment_envelope (hd : 0 < d)
    (data : SegmentData L F G H h k u v x y d p ρ κ ξ α β σ τ K) (i : D) :
    (κ*d*ρ ≤ shift L h k u v i x y ∧ shift L h k u v i x y ≤ ξ*d*ρ) ∧
    (α*d/(h*ρ) ≤ -shift F h k u v i x y ∧ -shift F h k u v i x y ≤ β*d/(h*ρ)) ∧
    (α*d/(h*ρ) ≤ -shift G h k u v i x y ∧ -shift G h k u v i x y ≤ β*d/(h*ρ)) ∧
    (σ*d/(h^2*ρ^3) ≤ -shift H h k u v i x y ∧
      -shift H h k u v i x y ≤ τ*d/(h^2*ρ^3)) := by
  have l := along_bounds hd (data.value i)
  have f := along_negative hd (data.dx i)
  have g := along_negative hd (data.dy i)
  have r := along_negative hd (data.dxy i)
  rw [mul_right_comm κ ρ d,mul_right_comm ξ ρ d] at l
  simp only [div_mul_eq_mul_div] at f g r
  exact ⟨l,f,g,r⟩

theorem segment_oscillation (hp : 0 < p)
    (data : SegmentData L F G H h k u v x y d p ρ κ ξ α β σ τ K) (i j : D) :
    |shift F h k u v i x y - shift F h k u v j x y| ≤ K*p/(h*ρ) ∧
    |shift G h k u v i x y - shift G h k u v j x y| ≤ K*p/(h*ρ) := by
  have f := between_bound (h := h) hp (data.acrossX i j)
  have g := between_bound (h := h) hp (data.acrossY i j)
  rw [div_mul_eq_mul_div] at f g
  exact ⟨f,g⟩

end RatioSegment
