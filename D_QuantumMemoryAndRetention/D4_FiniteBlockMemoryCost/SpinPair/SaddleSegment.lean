import SaddleLines

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set RatioSegment
open ArcDifferential (Coord D ei ej direction crossDir Parameters forward controls convex_norm)
set_option maxHeartbeats 1650000

variable {p : Data} {r : ℝ} {δ η θ : ℝ}

structure LocalControl (δ θ : ℝ) (K : Set Parameters) (p : Data) (r : ℝ) : Prop where
  signs : ∀ v ∈ K, forward v
  test : ∀ d e f x : Coord, ‖x‖ < δ → p.params r d e f ∈ K → localBounds True δ θ p d e f x

theorem localBounds.mono {A B : Prop} {d e f x : Coord}
    (h : localBounds A η θ p d e f x) (hle : δ ≤ η) (hab : B → A) :
    localBounds B δ θ p d e f x :=
  ⟨h.1,h.2.1,h.2.2.1.mono hle hab,h.2.2.2.1.mono hle hab,h.2.2.2.2.mono hle hab⟩

variable {I : Type} {k x y d w : ℝ} {u v : I → ℝ} {K T : Set Parameters}

structure Cell (δ : ℝ) (K T : Set Parameters) (p : Data) (r k : ℝ)
    (u v : I → ℝ) (x y d w : ℝ) : Prop where
  source : ‖p.loc p.H x y‖ < δ
  target : ∀ i, ‖p.loc k (x+u i) (y+v i)‖ < δ
  shifts : ∀ i, let V := direction p.H k u v i d
                p.params r V ei ej ∈ K ∧ p.params r ei V ej ∈ K ∧
                p.params r ej V ei ∈ K ∧ p.params r ei ej V ∈ K
  across : ∀ i j, let V := crossDir u v i j w
                  p.params r ei V ej ∈ T ∧ p.params r ej V ei ∈ T

theorem Cell.track (h : Cell δ K T p r k u v x y d w) (hd : 0 < d)
    (i : I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) d) :
    ‖SaddleResponse.track p p.H k u v i x y d s‖ < δ := by
  have m : SaddleResponse.track p p.H k u v i x y d s =
      (1-s/d) • p.loc p.H x y + (s/d) • p.loc k (x+u i) (y+v i) := by
    ext <;> simp [SaddleResponse.track,Data.loc] <;> ring
  rw [m]
  exact convex_norm h.source (h.target i) hd hs

theorem Cell.cross (h : Cell δ K T p r k u v x y d w) (hw : 0 < w)
    (i j : I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) w) :
    ‖crossTrack p k u v i j x y w s‖ < δ := by
  have m : crossTrack p k u v i j x y w s =
      (1-s/w) • p.loc k (x+u j) (y+v j) + (s/w) • p.loc k (x+u i) (y+v i) := by
    ext <;> simp [crossTrack,Data.loc] <;> ring
  rw [m]
  exact convex_norm (h.target j) (h.target i) hw hs

theorem scale₂ (p : Data) (b : ℝ) :
    b / (p.H*p.loss) = p.t^2*b := by
  have h := p.large
  have t := p.pos
  rw [Data.loss,Data.mass]
  field_simp

theorem scale₃ (p : Data) (b : ℝ) :
    b / (p.H^2*p.loss^3) = (p.t^3*p.mass)*b := by
  have h := p.large
  have t := p.pos
  rw [Data.loss,Data.mass]
  field_simp

theorem segment [Nonempty I] (e : Active p θ) (hδ : 0 < δ)
    (hd : 0 < d) (hw : 0 < w) (h : Cell δ K T p r k u v x y d w)
    (hk : LocalControl δ θ K p r)
    (ht : ∀ d e f z : Coord, ‖z‖ < δ → p.params r d e f ∈ T →
      localBounds False δ θ p d e f z) :
    Partials (p.L θ) (p.F θ) (p.G θ) (p.J θ) p.H x y ∧
    (∀ i, Partials (p.L θ) (p.F θ) (p.G θ) (p.J θ) k (x+u i) (y+v i)) ∧
    SegmentData (p.L θ) (p.F θ) (p.G θ) (p.J θ) p.H k u v x y d w p.loss
      δ δ⁻¹ δ δ⁻¹ δ δ⁻¹ δ⁻¹ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨e.partials (hk.test _ _ _ _ h.source (h.shifts i₀).1).1,
    fun i => e.partials (hk.test _ _ _ _ (h.target i) (h.shifts i).1).1,?_⟩
  constructor
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).1
    have b := a.2.2.1
    refine ⟨_,(e.along a.1).1,?_,?_⟩
    · have h := mul_le_mul_of_nonneg_left b.lower p.loss_pos.le
      rw [Data.loss,← mul_assoc,div_mul_eq_mul_div _ _ (D _ _ _),div_mul_cancel₀ _ p.mass_pos.ne'] at h
      rw [mul_comm δ]
      exact h
    · have h := mul_le_mul_of_nonneg_left (b.upper hδ) p.loss_pos.le
      rw [Data.loss,← mul_assoc,div_mul_eq_mul_div _ _ (D _ _ _),div_mul_cancel₀ _ p.mass_pos.ne'] at h
      rw [mul_comm δ⁻¹]
      exact h
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).2.1
    rw [scale₂ p,scale₂ p]
    exact ⟨_,(e.along a.1).2.1,a.2.2.2.1.negative hδ (sq_nonneg _)⟩
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).2.2.1
    rw [scale₂ p,scale₂ p]
    exact ⟨_,(e.along a.1).2.2.1,a.2.2.2.1.negative hδ (sq_nonneg _)⟩
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).2.2.2
    rw [scale₃ p,scale₃ p]
    have t := a.2.2.2.2.negative hδ (mul_pos (pow_pos p.pos 3) p.mass_pos).le
    rw [mul_assoc _ _ (_ / p.mass),mul_div_cancel₀ _ p.mass_pos.ne'] at t
    exact ⟨_,(e.along a.1).2.2.2,t⟩
  · intro i j s hs
    have a := ht _ _ _ _ (h.cross hw i j hs) (h.across i j).1
    rw [scale₂ p]
    exact ⟨_,(e.across a.1).1,a.2.2.2.1.symmetric hδ (sq_nonneg _)⟩
  intro i j s hs
  have a := ht _ _ _ _ (h.cross hw i j hs) (h.across i j).2
  rw [scale₂ p]
  exact ⟨_,(e.across a.1).2,a.2.2.2.1.symmetric hδ (sq_nonneg _)⟩

end SaddleResponse
