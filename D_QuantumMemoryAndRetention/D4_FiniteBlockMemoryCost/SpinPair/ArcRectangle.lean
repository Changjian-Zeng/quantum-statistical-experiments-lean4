import ArcSegment
import GridCells

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact Set RatioSegment
set_option maxHeartbeats 2100000

variable {p : Node} {δ θ : ℝ} {K T : Set Parameters}

structure Window (δ θ : ℝ) (K T : Set Parameters) : Prop where
  pos : 0 < δ
  low : 0 < θ
  high : θ < π/2
  inside : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1
  forward : ∀ p : Node, near δ p → LocalControl δ θ K p
  across : ∀ p : Node, near δ p → ∀ d e f z : Coord, ‖z‖ < δ → p.params d e f ∈ T →
    localBounds False δ θ p d e f z

theorem windows :
    ∃ ρ > 0, ∀ M : ℝ, 0 ≤ M → ∀ {θ : ℝ}, 0 < θ → θ < π/2 →
    ∀ {K T : Set Parameters}, IsCompact K → IsCompact T →
    (∀ v ∈ K, admissible ρ M v) → (∀ v ∈ T, admissible ρ M v) →
    (∀ v ∈ K, forward v) → ∃ δ > 0, Window δ θ K T := by
  obtain ⟨ρ,hρ,g⟩ := neighborhood
  refine ⟨ρ,hρ,?_⟩
  intro M hm θ ha hb K T hk ht ok ot sign
  obtain ⟨u,hu,f⟩ := g M hm ha hb hk ok
  obtain ⟨v,hv,h⟩ := g M hm ha hb ht ot
  refine ⟨min u v,lt_min hu hv,lt_min hu hv,ha,hb,fun a b => (ok a b).1,?_,?_⟩
  · intro p hp
    have j := min_le_left u v
    exact ⟨sign,fun d e t x hx he =>
      (f p d e t x (hp.mono j) (hx.trans_le j) he).mono j (fun _ => sign)⟩
  intro p hp d e t x hx he
  have j := min_le_right u v
  exact (h p d e t x (hp.mono j) (hx.trans_le j) he).mono j False.elim

def translated (a b : ℝ) (L : Field3) : Field3 := fun h x y => L h (a+x) (b+y)

variable {L F G J : Field3} {h k x y a b d w : ℝ} {I : Type} {u v : I → ℝ}

theorem translated_partials (q : Partials L F G J h (a+x) (b+y)) :
    Partials (translated a b L) (translated a b F) (translated a b G) (translated a b J) h x y := by
  have l := q.dx.comp x ((hasDerivAt_id' x).const_add a)
  have r := q.dy.comp y ((hasDerivAt_id' y).const_add b)
  have m := q.dxy.comp y ((hasDerivAt_id' y).const_add b)
  rw [mul_one] at l r m
  exact ⟨l,r,m⟩

theorem translated_segment {ρ κ ξ α β σ τ B : ℝ}
    (q : SegmentData L F G J h k u v (a+x) (b+y) d w ρ κ ξ α β σ τ B) :
    SegmentData (translated a b L) (translated a b F) (translated a b G) (translated a b J)
      h k u v x y d w ρ κ ξ α β σ τ B := by
  have r (A : Field3) (i : I) : along (translated a b A) h k u v i x y d =
      along A h k u v i (a+x) (b+y) d := by
    funext s
    simp only [along,translated,add_assoc]
  have l (A : Field3) (i j : I) : betweenShifts (translated a b A) k u v i j x y w =
      betweenShifts A k u v i j (a+x) (b+y) w := by
    funext s
    simp only [betweenShifts,translated,add_assoc]
  constructor
  · exact fun i => by rw [r]; exact q.value i
  · exact fun i => by rw [r]; exact q.dx i
  · exact fun i => by rw [r]; exact q.dy i
  · exact fun i => by rw [r]; exact q.dxy i
  · exact fun i j => by rw [l]; exact q.acrossX i j
  exact fun i j => by rw [l]; exact q.acrossY i j

structure Margins (δ d ε gap err : ℝ) (p : Node) : Prop where
  spread : ε ≤ δ^2
  tolerance : 0 ≤ err
  small : err ≤ 1/4
  step : (δ⁻¹/p.q)*d/(p.H*p.t) ≤ 1/4
  edge : 16*err < (δ/p.q)*d/(p.H*p.t)
  interior : 32*err < min ((δ/p.q)^2/2) (δ/p.q^2) *
    (d^2/(p.H^2*p.t^2)+d/(p.H^2*p.t^3))
  separation : gap + 2*err ≤ δ*d*p.t

variable [Fintype I] [Nonempty I] {μ : I → ℝ} {m n : ℕ} {R : Fin m → Fin n → ℝ}
  {i : Fin m} {j : Fin n} {ε gap err : ℝ}

def gridCell (win : Window δ θ K T) (hp : near δ p) (hd : 0 < d) (hw : 0 < w)
    (bounds : Margins δ d ε gap err p)
    (geo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p k u v (a+x) (b+y) d w)
    (data : RatioGrid.Vertices μ (shift (translated a b (p.L θ)) p.H k u v) err R i j) :
    RatioGrid.Cell μ R i j d w ε gap := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h : Interior p.c p.s p.r := win.inside _ ((geo 0 z 0 z).shifts (Classical.arbitrary I)).1
  have e : Active p θ := ⟨h,AngleCenter.size_pos h hp.1 hp.2.2.2,hp.1,win.low,win.high⟩
  have f (x) (hx : x ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ Icc (0:ℝ) 1) :=
    segment e hp win.pos hd hw (geo x hx y hy) (win.forward p hp) (win.across p hp)
  have hδ := win.pos
  have hq : 0 < p.q := q_pos h
  have hb : 0 ≤ δ⁻¹/p.q := by positivity
  refine ⟨translated a b (p.L θ),translated a b (p.F θ),translated a b (p.G θ),
    translated a b (p.J θ),u,v,p.H,k,p.t,δ,δ⁻¹,δ/p.q,δ⁻¹/p.q,δ/p.q^2,δ⁻¹/p.q^2,
    δ⁻¹/p.q,err,e.size,hp.1,by positivity,hb,hb,?_,bounds.tolerance,bounds.small,bounds.step,
    bounds.edge,bounds.interior,bounds.separation,?_,?_,?_,data⟩
  · exact (mul_le_mul_of_nonneg_left bounds.spread hb).trans_eq (by field_simp)
  · exact fun x hx y hy => translated_partials (f x hx y hy).1
  · intro x hx y hy i
    apply translated_partials
    simpa only [add_assoc] using (f x hx y hy).2.1 i
  exact fun x hx y hy => translated_segment (f x hx y hy).2.2

end ArcDifferential

