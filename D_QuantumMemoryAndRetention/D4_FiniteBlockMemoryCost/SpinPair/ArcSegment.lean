import ArcLines

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact Set RatioSegment
set_option maxHeartbeats 2000000

variable {p : Node} {δ η θ : ℝ}

structure LocalControl (δ θ : ℝ) (K : Set Parameters) (p : Node) : Prop where
  signs : ∀ v ∈ K, forward v
  test : ∀ d e f x : Coord, ‖x‖ < δ → p.params d e f ∈ K → localBounds True δ θ p d e f x

theorem controls.mono {A B : Prop} {x : ℝ} (h : controls A η x) (hle : δ ≤ η) (hab : B → A) :
    controls B δ x :=
  ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (abs_nonneg x)) h.1,
    fun b => hle.trans_lt (h.2 (hab b))⟩

theorem localBounds.mono {A B : Prop} {d e f x : Coord}
    (h : localBounds A η θ p d e f x) (hle : δ ≤ η) (hab : B → A) :
    localBounds B δ θ p d e f x :=
  ⟨h.1,h.2.1,h.2.2.1.mono hle hab,h.2.2.2.1.mono hle hab,h.2.2.2.2.mono hle hab⟩

theorem near.mono (h : near δ p) (hle : δ ≤ η) : near η p :=
  ⟨h.1,h.2.1.trans_le hle,h.2.2⟩

theorem controls.lower {x : ℝ} (h : controls True δ x) : δ ≤ x := (h.2 trivial).le

theorem controls.absolute {A : Prop} {x : ℝ} (h : controls A δ x) (hd : 0 < δ) :
    |x| ≤ δ⁻¹ := by
  rw [← one_div, le_div_iff₀ hd,mul_comm]
  exact h.1.le

theorem controls.upper {x : ℝ} (h : controls True δ x) (hd : 0 < δ) :
    x ≤ δ⁻¹ := (le_abs_self _).trans (h.absolute hd)

theorem convex_norm {z w : Coord} {s d : ℝ} (hz : ‖z‖ < δ) (hw : ‖w‖ < δ)
    (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) d) :
    ‖(1-s/d) • z + (s/d) • w‖ < δ := by
  rw [← mem_ball_zero_iff] at hz hw ⊢
  exact convex_ball (0:Coord) δ hz hw (sub_nonneg.mpr ((div_le_one hd).mpr hs.2))
    (div_nonneg hs.1 hd.le) (sub_add_cancel _ _)

variable {I : Type} {k x y d w : ℝ} {u v : I → ℝ} {K T : Set Parameters}

structure Cell (δ : ℝ) (K T : Set Parameters) (p : Node) (k : ℝ)
    (u v : I → ℝ) (x y d w : ℝ) : Prop where
  source : ‖p.loc p.H x y‖ < δ
  target : ∀ i, ‖p.loc k (x+u i) (y+v i)‖ < δ
  shifts : ∀ i, let V := direction p.H k u v i d
                p.params V ei ej ∈ K ∧ p.params ei V ej ∈ K ∧
                p.params ej V ei ∈ K ∧ p.params ei ej V ∈ K
  across : ∀ i j, let V := crossDir u v i j w
                  p.params ei V ej ∈ T ∧ p.params ej V ei ∈ T

theorem Cell.track (h : Cell δ K T p k u v x y d w) (hd : 0 < d)
    (i : I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) d) :
    ‖ArcDifferential.track p p.H k u v i x y d s‖ < δ := by
  have m : ArcDifferential.track p p.H k u v i x y d s =
      (1-s/d) • p.loc p.H x y + (s/d) • p.loc k (x+u i) (y+v i) := by
    ext <;> simp [ArcDifferential.track,Node.loc] <;> ring
  rw [m]
  exact convex_norm h.source (h.target i) hd hs

theorem Cell.cross (h : Cell δ K T p k u v x y d w) (hw : 0 < w)
    (i j : I) {s : ℝ} (hs : s ∈ Icc (0:ℝ) w) :
    ‖crossTrack p k u v i j x y w s‖ < δ := by
  have m : crossTrack p k u v i j x y w s =
      (1-s/w) • p.loc k (x+u j) (y+v j) + (s/w) • p.loc k (x+u i) (y+v i) := by
    ext <;> simp [crossTrack,Node.loc] <;> ring
  rw [m]
  exact convex_norm (h.target j) (h.target i) hw hs

def Node.q (p : Node) := AngleContact.q p.c p.s p.r

theorem scale₂ (e : Active p θ) (a : near δ p) (b : ℝ) :
    b / p.q / (p.H*p.t) = p.t^2*b := by
  have h := e.size
  have t := a.1
  have u : 0 < p.q := q_pos e.inside
  have z : p.H*p.q*p.t^3 = 1 := a.2.2.2
  field_simp
  linear_combination -b*z

theorem scale₃ (e : Active p θ) (a : near δ p) (b : ℝ) :
    b / p.q^2 / (p.H^2*p.t^3) = p.t^3*b := by
  have h := e.size
  have t := a.1
  have u : 0 < p.q := q_pos e.inside
  have z : p.H*p.q*p.t^3 = 1 := a.2.2.2
  field_simp
  linear_combination -b*(p.H*p.q*p.t^3+1)*z

theorem controls.negative {x t : ℝ} (h : controls True δ (-x)) (hd : 0 < δ) (ht : 0 ≤ t) :
    -(t*δ⁻¹) ≤ t*x ∧ t*x ≤ -(t*δ) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (h.upper hd) ht]
  · linarith only [mul_le_mul_of_nonneg_left h.lower ht]

theorem controls.symmetric {x t : ℝ} (h : controls False δ (-x)) (hd : 0 < δ) (ht : 0 ≤ t) :
    -(t*δ⁻¹) ≤ t*x ∧ t*x ≤ t*δ⁻¹ := by
  rw [← abs_le,abs_mul,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [← abs_neg]
  exact h.absolute hd

theorem segment [Nonempty I] (e : Active p θ) (hp : near δ p) (hδ : 0 < δ)
    (hd : 0 < d) (hw : 0 < w) (h : Cell δ K T p k u v x y d w)
    (hk : LocalControl δ θ K p)
    (ht : ∀ d e f z : Coord, ‖z‖ < δ → p.params d e f ∈ T →
      localBounds False δ θ p d e f z) :
    Partials (p.L θ) (p.F θ) (p.G θ) (p.J θ) p.H x y ∧
    (∀ i, Partials (p.L θ) (p.F θ) (p.G θ) (p.J θ) k (x+u i) (y+v i)) ∧
    SegmentData (p.L θ) (p.F θ) (p.G θ) (p.J θ) p.H k u v x y d w p.t
      δ δ⁻¹ (δ/p.q) (δ⁻¹/p.q) (δ/p.q^2) (δ⁻¹/p.q^2) (δ⁻¹/p.q) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨e.partials (hk.test _ _ _ _ h.source (h.shifts i₀).1).1,
    fun i => e.partials (hk.test _ _ _ _ (h.target i) (h.shifts i).1).1,?_⟩
  constructor
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).1
    have b := a.2.2.1
    exact ⟨_,(e.along a.1).1,by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left b.lower hp.1.le,
      by rw [mul_comm δ⁻¹]; exact mul_le_mul_of_nonneg_left (b.upper hδ) hp.1.le⟩
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).2.1
    rw [scale₂ e hp,scale₂ e hp]
    exact ⟨_,(e.along a.1).2.1,a.2.2.2.1.negative hδ (sq_nonneg _)⟩
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).2.2.1
    rw [scale₂ e hp,scale₂ e hp]
    exact ⟨_,(e.along a.1).2.2.1,a.2.2.2.1.negative hδ (sq_nonneg _)⟩
  · intro i s hs
    have a := hk.test _ _ _ _ (h.track hd i hs) (h.shifts i).2.2.2
    rw [scale₃ e hp,scale₃ e hp]
    exact ⟨_,(e.along a.1).2.2.2,a.2.2.2.2.negative hδ (pow_nonneg hp.1.le _)⟩
  · intro i j s hs
    have a := ht _ _ _ _ (h.cross hw i j hs) (h.across i j).1
    rw [scale₂ e hp]
    exact ⟨_,(e.across a.1).1,a.2.2.2.1.symmetric hδ (sq_nonneg _)⟩
  intro i j s hs
  have a := ht _ _ _ _ (h.cross hw i j hs) (h.across i j).2
  rw [scale₂ e hp]
  exact ⟨_,(e.across a.1).2,a.2.2.2.1.symmetric hδ (sq_nonneg _)⟩

end ArcDifferential

