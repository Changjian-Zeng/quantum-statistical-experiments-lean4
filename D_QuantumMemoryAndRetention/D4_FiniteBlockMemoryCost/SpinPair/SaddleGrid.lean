import SaddleIntegerWindow

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set RatioSegment GroupDifference
open ArcDifferential (Index Parameters translated Sample Samples)
set_option maxHeartbeats 1800000

variable {p : Data} {δ θ B t : ℝ} {K T : Set Parameters}
  {I : Type} [Fintype I] [Nonempty I] {μ : I → ℝ} {k a b x y d w r : ℝ} {u v : I → ℝ}

theorem Certified.vertex (c : Certified δ θ B K T) (hp : Near δ p t)
    (hd : 0 < d) (hw : 0 < w) (h : Cell δ K T p t k u v (a+x) (b+y) d w)
    (s : Sample μ (p.node t) k u v (a+x) (b+y) r) :
    ∃ t, RatioPanel.Vertex μ (shift (translated a b (p.L θ)) p.H k u v)
      (B/p.H^3) x y t r := by
  obtain ⟨z,Z,hn,hi,hj,hZ,hr⟩ := s
  change (z.N:ℝ) = p.H at hn
  let j := Classical.arbitrary I
  have m : p.root t ∈ Prod.fst '' K := ⟨_,(h.shifts j).1,rfl⟩
  have act : Active p θ := ⟨p.inside,p.large,p.pos,c.win.low,c.win.high⟩
  have bnd := (segment act c.win.pos hd hw h (c.win.forward p t hp) (c.win.across p t hp)).2.2
  have g := c.integer.bound _ _ hp m
  have f := g z (by simpa only [Data.place,hn,hi,hj] using h.source)
  have q (i : I) := g (Z i) (by
    simpa only [Data.place,(hZ i).1,(hZ i).2.1,(hZ i).2.2] using h.target i)
  refine ⟨δ*d*p.loss - 2*(B/p.H^3),p.entry z,p.L θ p.H (a+x) (b+y),fun i => p.entry (Z i),
    f.1,?_,fun i _ => (q i).1,?_,?_,hr⟩
  · rw [Data.actual p.pos]
    simpa only [Data.value,hn,hi,hj] using f.2.2
  · intro i _
    simp only [shift,translated,sub_add_cancel,Data.actual p.pos,← add_assoc]
    simpa only [Data.value,(hZ i).1,(hZ i).2.1,(hZ i).2.2] using (q i).2.2
  intro i _
  simpa only [shift,translated,sub_add_cancel,add_assoc] using
    (segment_envelope hd bnd i).1.1

variable {m n : ℕ} {R : Fin m → Fin n → ℝ} {i : Fin m} {j : Fin n} {ε gap : ℝ}

def Certified.cell (c : Certified δ θ B K T) (hp : Near δ p t) (hd : 0 < d) (hw : 0 < w)
    (bounds : Margins δ d ε gap (B/p.H^3) p)
    (geo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p t k u v (a+x) (b+y) d w)
    (s : Samples μ (p.node t) k u v a b R i j) :
    RatioGrid.Cell μ R i j d w ε gap := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have t : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact gridCell c.win hp hd hw bounds geo
    ⟨c.vertex hp hd hw (geo 1 t 1 t) s.center,
      fun l => c.vertex hp hd hw (geo 0 z 1 t) (s.row l),
      fun l => c.vertex hp hd hw (geo 1 t 0 z) (s.col l),
      fun l => c.vertex hp hd hw (geo 0 z 0 z) (s.diagonal l)⟩

theorem Certified.profile (c : Certified δ θ B K T) (hp : Near δ p t) (hd : 0 < d) (hw : 0 < w)
    (bounds : Margins δ d ε gap (B/p.H^3) p)
    (geo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p t k u v (a+x) (b+y) d w)
    (s : Samples μ (p.node t) k u v a b R i j)
    (pos : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1) (width : w ≤ ε*d) :
    0 < R i j ∧ R i j ≤ exp (-gap) ∧ 0 < mixed R i j :=
  RatioGrid.cell_profile pos mass hd hw width (c.cell hp hd hw bounds geo s)

end SaddleResponse
