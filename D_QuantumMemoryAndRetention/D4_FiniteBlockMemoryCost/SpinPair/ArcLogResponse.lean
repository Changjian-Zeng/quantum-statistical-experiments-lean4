import ArcMixed

noncomputable section
namespace ArcDifferential
open Real Filter Topology Set AngleContact AngleLogTilt
set_option maxHeartbeats 1400000

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {p : ι → Node} {C S R a θ : ℝ}

structure Path (l : Filter ι) where
  vec : ι → Coord
  dest : Coord
  tends : Tendsto vec l (𝓝 dest)

def Path.limit (d : Path l) (C S R : ℝ) := slope C S R d.dest

def Node.quot (p : Node) (θ : ℝ) (m : List Coord) := ratio p.base p.line p.t θ m 0

theorem Regime.zero (g : Regime l p C S R a θ) :
    Tendsto (fun n => (p n).moment θ []) l (𝓝 (exp (a-1/3)*AiryEquation.value a)) := by
  simpa using g.limit (fun d : Path l => d.tends) []

theorem Regime.positive (g : Regime l p C S R a θ) (ha : 0 < AiryEquation.value a) :
    ∀ᶠ n in l, 0 < (p n).moment θ [] :=
  g.zero.eventually_const_lt (mul_pos (exp_pos _) ha)

theorem Regime.quot (g : Regime l p C S R a θ) (ha : 0 < AiryEquation.value a)
    (m : List (Path l)) :
    Tendsto (fun n => (p n).quot θ (m.map (fun d => d.vec n))) l
      (𝓝 ((m.map (fun d => d.limit C S R)).prod * U AiryEquation.value m.length a)) := by
  have b := (g.limit (fun d : Path l => d.tends) m).div g.zero (mul_pos (exp_pos _) ha).ne'
  rw [mul_div_assoc,mul_div_mul_left _ _ (exp_pos _).ne'] at b
  exact b

def airyLog (x : ℝ) := log (AiryEquation.value x)

theorem Regime.first (g : Regime l p C S R a θ) (ha : 0 < AiryEquation.value a)
    (d : Path l) :
    Tendsto (fun n => D ((p n).logArc θ) (d.vec n) 0) l
      (𝓝 (d.limit C S R * deriv airyLog a)) := by
  have u := g.quot ha [d]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at u
  unfold airyLog
  rw [(AngleLogTilt.first airy_regular ha.ne').deriv]
  apply u.congr'
  filter_upwards [g.positive ha] with n hn
  exact ((Node.arc (g.inside n) (g.pos n) g.arc g.small).first hn.ne' (d.vec n)).deriv.symm

theorem Regime.second (g : Regime l p C S R a θ) (ha : 0 < AiryEquation.value a)
    (d e : Path l) :
    Tendsto (fun n => D (D ((p n).logArc θ) (d.vec n)) (e.vec n) 0) l
      (𝓝 (d.limit C S R * e.limit C S R * deriv (deriv airyLog) a)) := by
  have u := (g.quot ha [e,d]).sub ((g.quot ha [d]).mul (g.quot ha [e]))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil] at u
  unfold airyLog
  rw [(AngleLogTilt.second airy_regular ha.ne').deriv]
  convert! u.congr' (f₂ := fun n => D (D ((p n).logArc θ) (d.vec n)) (e.vec n) 0) ?_ using 2
  · norm_num
    ring
  filter_upwards [g.positive ha] with n hn
  exact ((Node.arc (g.inside n) (g.pos n) g.arc g.small).second hn.ne'
    (d.vec n) (e.vec n)).deriv.symm

theorem Regime.third (g : Regime l p C S R a θ) (ha : 0 < AiryEquation.value a)
    (d e f : Path l) :
    Tendsto (fun n => D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) 0) l
      (𝓝 (d.limit C S R * e.limit C S R * f.limit C S R * deriv (deriv (deriv airyLog)) a)) := by
  have b := (g.quot ha [f,e,d]).sub ((g.quot ha [e,d]).mul (g.quot ha [f]))
  have x := (g.quot ha [f,d]).sub ((g.quot ha [d]).mul (g.quot ha [f]))
  have y := (g.quot ha [f,e]).sub ((g.quot ha [e]).mul (g.quot ha [f]))
  have u := b.sub ((x.mul (g.quot ha [e])).add ((g.quot ha [d]).mul y))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil] at u
  unfold airyLog
  rw [(AngleLogTilt.third airy_regular ha.ne').deriv]
  convert! u.congr' (f₂ := fun n =>
    D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) 0) ?_ using 2
  · norm_num
    ring
  filter_upwards [g.positive ha] with n hn
  exact ((Node.arc (g.inside n) (g.pos n) g.arc g.small).third hn.ne'
    (d.vec n) (e.vec n) (f.vec n)).deriv.symm

end ArcDifferential

