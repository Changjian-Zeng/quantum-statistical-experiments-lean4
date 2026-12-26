import ArcIntegerWindow

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact Set RatioSegment GroupDifference
set_option maxHeartbeats 1800000

variable {p : Node} {δ θ B : ℝ} {K T : Set Parameters}
  {I : Type} [Fintype I] [Nonempty I] {μ : I → ℝ} {k a b x y d w r : ℝ} {u v : I → ℝ}

def Sample (μ : I → ℝ) (p : Node) (k : ℝ) (u v : I → ℝ) (x y r : ℝ) : Prop :=
  ∃ z : Index, ∃ Z : I → Index, (z.N:ℝ) = p.H ∧ (z.i:ℝ) = x ∧ (z.j:ℝ) = y ∧
    (∀ i, ((Z i).N:ℝ) = k ∧ ((Z i).i:ℝ) = x+u i ∧ ((Z i).j:ℝ) = y+v i) ∧
    r = z.entry p / (∑ i, μ i * (Z i).entry p)

theorem Certified.vertex (c : Certified δ θ B K T) (hp : near δ p)
    (hd : 0 < d) (hw : 0 < w) (h : Cell δ K T p k u v (a+x) (b+y) d w)
    (s : Sample μ p k u v (a+x) (b+y) r) :
    ∃ t, RatioPanel.Vertex μ (shift (translated a b (p.L θ)) p.H k u v)
      (B/p.H^3) x y t r := by
  obtain ⟨z,Z,hn,hi,hj,hZ,hr⟩ := s
  let j := Classical.arbitrary I
  have m : p.root ∈ Prod.fst '' K := ⟨_,(h.shifts j).1,rfl⟩
  have e : Interior p.c p.s p.r := c.win.inside _ (h.shifts j).1
  have act : Active p θ := ⟨e,AngleCenter.size_pos e hp.1 hp.2.2.2,hp.1,c.win.low,c.win.high⟩
  have bnd := (segment act hp c.win.pos hd hw h (c.win.forward p hp) (c.win.across p hp)).2.2
  have g := c.integer.bound _ hp m
  have f := g z (by simpa only [Index.place,hn,hi,hj] using h.source)
  have q (i : I) := g (Z i) (by
    simpa only [Index.place,(hZ i).1,(hZ i).2.1,(hZ i).2.2] using h.target i)
  refine ⟨δ*d*p.t - 2*(B/p.H^3),z.entry p,p.L θ p.H (a+x) (b+y),fun i => (Z i).entry p,
    f.1,?_,fun i _ => (q i).1,?_,?_,hr⟩
  · rw [Node.actual hp.1]
    simpa only [Index.value,hn,hi,hj] using f.2.2
  · intro i _
    simp only [shift,translated,sub_add_cancel,Node.actual hp.1,← add_assoc]
    simpa only [Index.value,(hZ i).1,(hZ i).2.1,(hZ i).2.2] using (q i).2.2
  intro i _
  simpa only [shift,translated,sub_add_cancel,add_assoc] using
    (segment_envelope hd bnd i).1.1

variable {m n : ℕ} {R : Fin m → Fin n → ℝ} {i : Fin m} {j : Fin n} {ε gap : ℝ}

structure Samples (μ : I → ℝ) (p : Node) (k : ℝ) (u v : I → ℝ) (a b : ℝ)
    (R : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) : Prop where
  center : Sample μ p k u v (a+1) (b+1) (R i j)
  row : i.val+1 < m → Sample μ p k u v (a+0) (b+1) (pad R (i.val+1) j)
  col : j.val+1 < n → Sample μ p k u v (a+1) (b+0) (pad R i (j.val+1))
  diagonal : i.val+1 < m ∧ j.val+1 < n →
    Sample μ p k u v (a+0) (b+0) (pad R (i.val+1) (j.val+1))

def Certified.cell (c : Certified δ θ B K T) (hp : near δ p) (hd : 0 < d) (hw : 0 < w)
    (bounds : Margins δ d ε gap (B/p.H^3) p)
    (geo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p k u v (a+x) (b+y) d w)
    (s : Samples μ p k u v a b R i j) :
    RatioGrid.Cell μ R i j d w ε gap := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have t : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact gridCell c.win hp hd hw bounds geo
    ⟨c.vertex hp hd hw (geo 1 t 1 t) s.center,
      fun l => c.vertex hp hd hw (geo 0 z 1 t) (s.row l),
      fun l => c.vertex hp hd hw (geo 1 t 0 z) (s.col l),
      fun l => c.vertex hp hd hw (geo 0 z 0 z) (s.diagonal l)⟩

theorem Certified.profile (c : Certified δ θ B K T) (hp : near δ p) (hd : 0 < d) (hw : 0 < w)
    (bounds : Margins δ d ε gap (B/p.H^3) p)
    (geo : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p k u v (a+x) (b+y) d w)
    (s : Samples μ p k u v a b R i j)
    (pos : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1) (width : w ≤ ε*d) :
    0 < R i j ∧ R i j ≤ exp (-gap) ∧ 0 < mixed R i j :=
  RatioGrid.cell_profile pos mass hd hw width (c.cell hp hd hw bounds geo s)

end ArcDifferential

