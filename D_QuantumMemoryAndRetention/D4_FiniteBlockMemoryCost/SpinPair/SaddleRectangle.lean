import SaddleSegment

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set RatioSegment
open ArcDifferential (Parameters Coord forward translated translated_partials translated_segment)
set_option maxHeartbeats 1800000

theorem Near.mono {p : Data} {r δ η : ℝ} (h : Near δ p r) (e : δ ≤ η) :
    Near η p r := by
  have u := p.large
  exact ⟨h.inside,h.horizontal,h.below,h.radius,h.close.trans_le e,
    h.growth.trans_le (mul_le_mul_of_nonneg_right e (by positivity))⟩

variable {p : Data} {r : ℝ} {δ θ : ℝ} {K T : Set Parameters}

structure Window (δ θ : ℝ) (K T : Set Parameters) : Prop where
  pos : 0 < δ
  low : 0 < θ
  high : θ < π/2
  inside : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1
  forward : ∀ (p : Data) (r : ℝ), Near δ p r → LocalControl δ θ K p r
  across : ∀ (p : Data) (r : ℝ), Near δ p r → ∀ d e f z : Coord, ‖z‖ < δ → p.params r d e f ∈ T →
    localBounds False δ θ p d e f z

theorem windows {θ : ℝ} (ha : 0 < θ) (hb : θ ≤ π/4)
    {K T : Set Parameters} (hk : IsCompact K) (ht : IsCompact T)
    (ok : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1)
    (ot : ∀ v ∈ T, Interior v.1.1 v.1.2.1 v.1.2.2.1)
    (sign : ∀ v ∈ K, forward v) : ∃ δ > 0, Window δ θ K T := by
  obtain ⟨u,hu,f⟩ := neighborhood ha hb hk ok
  obtain ⟨v,hv,h⟩ := neighborhood ha hb ht ot
  refine ⟨min u v,lt_min hu hv,lt_min hu hv,ha,by linarith [pi_pos],ok,?_,?_⟩
  · intro p r hp
    have j := min_le_left u v
    exact ⟨sign,fun d e t x hx he =>
      (f p r d e t x (hp.mono j) (hx.trans_le j) he).mono j (fun _ => sign)⟩
  intro p r hp d e t x hx he
  have j := min_le_right u v
  exact (h p r d e t x (hp.mono j) (hx.trans_le j) he).mono j False.elim

variable {k a b d w : ℝ} {I : Type} {u v : I → ℝ}

structure Margins (δ d ε gap err : ℝ) (p : Data) : Prop where
  spread : ε ≤ δ^2
  tolerance : 0 ≤ err
  small : err ≤ 1/4
  step : δ⁻¹*d/(p.H*p.loss) ≤ 1/4
  edge : 16*err < δ*d/(p.H*p.loss)
  interior : 32*err < min (δ^2/2) δ *
    (d^2/(p.H^2*p.loss^2)+d/(p.H^2*p.loss^3))
  separation : gap + 2*err ≤ δ*d*p.loss

variable [Fintype I] [Nonempty I] {μ : I → ℝ} {m n : ℕ} {R : Fin m → Fin n → ℝ}
  {i : Fin m} {j : Fin n} {ε gap err : ℝ}

def gridCell (win : Window δ θ K T) (hp : Near δ p r) (hd : 0 < d) (hw : 0 < w)
    (bounds : Margins δ d ε gap err p)
    (geo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p r k u v (a+x) (b+y) d w)
    (data : RatioGrid.Vertices μ (shift (translated a b (p.L θ)) p.H k u v) err R i j) :
    RatioGrid.Cell μ R i j d w ε gap := by
  have e : Active p θ := ⟨p.inside,p.large,p.pos,win.low,win.high⟩
  have f (x) (hx : x ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ Icc (0:ℝ) 1) :=
    segment e win.pos hd hw (geo x hx y hy) (win.forward p r hp) (win.across p r hp)
  have hδ := win.pos
  have hb : 0 ≤ δ⁻¹ := by positivity
  refine ⟨translated a b (p.L θ),translated a b (p.F θ),translated a b (p.G θ),
    translated a b (p.J θ),u,v,p.H,k,p.loss,δ,δ⁻¹,δ,δ⁻¹,δ,δ⁻¹,
    δ⁻¹,err,e.size,p.loss_pos,by positivity,hb,hb,?_,bounds.tolerance,bounds.small,bounds.step,
    bounds.edge,bounds.interior,bounds.separation,?_,?_,?_,data⟩
  · exact (mul_le_mul_of_nonneg_left bounds.spread hb).trans_eq (by field_simp)
  · exact fun x hx y hy => translated_partials (f x hx y hy).1
  · intro x hx y hy i
    apply translated_partials
    simpa only [add_assoc] using (f x hx y hy).2.1 i
  exact fun x hx y hy => translated_segment (f x hx y hy).2.2

end SaddleResponse
