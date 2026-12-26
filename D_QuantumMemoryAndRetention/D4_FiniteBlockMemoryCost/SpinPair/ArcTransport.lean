import ArcOffset

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact AngleCenter AngleLogTilt
set_option maxHeartbeats 1850000

def Expansion.translate (A : Expansion) (x : Coord) : Expansion where
  domain p := A.domain (x+p)
  stable {p} h d := by simpa only [add_assoc] using A.stable h d
  val p := A.val (x+p)
  one d p := A.one d (x+p)
  two d e p := A.two d e (x+p)
  three d e f p := A.three d e f (x+p)
  dx {p} h d := by simpa only [add_assoc] using A.dx h d
  dy {p} h d e := by simpa only [add_assoc] using A.dy h d e
  dz {p} h d e f := by simpa only [add_assoc] using A.dz h d e f

variable {ι : Type*} {l : Filter ι} {P : ι → Node} {C S R a θ : ℝ} {x : ι → Coord}

theorem Regime.flat_translate (g : Regime l P C S R a θ) (hx : Tendsto x l (𝓝 0))
    {z b : ι → ℝ} {Z : ℝ} (pos : 0 < Z)
    (hz : Tendsto z l (𝓝 Z)) (hb : Tendsto b l (𝓝 Z))
    (h : Tendsto (fun n => (z n-b n)/(P n).t) l (𝓝 0)) (L : Form) :
    Flat l (fun n => (atom (P n).t ((P n).H*z n) ((P n).H*b n) L).translate (x n)) := by
  let w := fun n => z n + L (x n) * q (P n).c (P n).s (P n).r * (P n).t^2
  have m : Tendsto (fun n => L (x n)) l (𝓝 0) := by
    simpa using (form_limit (l := l) ⟨x,0,hx⟩ L)
  have u := m.mul (q_limit g.base g.hc g.hs g.hr)
  have hw : Tendsto w l (𝓝 Z) := by simpa using hz.add (u.mul (g.ht.pow 2))
  have hd : Tendsto (fun n => (w n-b n)/(P n).t) l (𝓝 0) := by
    have k := h.add (u.mul g.ht)
    simp only [zero_mul,add_zero] at k
    apply k.congr'
    filter_upwards with n
    have ht := g.pos n
    unfold w
    field_simp
    ring
  have hv := g.flat pos hw hb hd L
  have eq (n : ι) : (P n).H*w n = (P n).H*z n + L (x n)/(P n).t := by
    have ht := g.pos n
    unfold w
    field_simp
    linear_combination L (x n) * g.eq n
  refine ⟨?_,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · simpa only [Expansion.translate,atom,point,eq,map_zero,zero_div,add_zero] using hv.valid
  · simpa only [Expansion.translate,atom,point,eq,map_zero,zero_div,add_zero] using hv.one d
  · simpa only [Expansion.translate,atom,point,eq,map_zero,zero_div,add_zero] using hv.two d e
  simpa only [Expansion.translate,atom,point,eq,map_zero,zero_div,add_zero] using hv.three d e f

theorem Regime.correction_shift (g : Regime l P C S R a θ) (hx₀ : Tendsto x l (𝓝 0)) :
    Flat l (fun n => (P n).correction.translate (x n)) := by
  have hx : Tendsto (fun n => X (P n).r) l (𝓝 (X R)) :=
    (g.hr.pow 2).div ((g.hr.pow 2).const_add 1) (den_pos _).ne'
  have hy := AngleNormalize.coordinate_limit g.base (Eventually.of_forall g.inside)
    g.hc g.hs g.hr g.ht (Eventually.of_forall g.eq) g.arg
  have hY := Y_limit g.hc g.hs g.hr
  have hr := X_range g.base.radius
  have hs := Y_range g.base
  have u := (g.arg.mul ((q_limit g.base g.hc g.hs g.hr).div (B_limit g.base g.hc g.hs g.hr)
    (B_pos g.base).ne')).mul g.ht
  rw [mul_zero] at u
  have v : Tendsto (fun n => (Y (P n).c (P n).s (P n).r - (P n).y)/(P n).t) l (𝓝 0) := by
    apply u.congr'
    filter_upwards with n
    have hn := g.pos n
    rw [deviation (y := (P n).y) (g.inside n) (g.eq n) (a := (P n).offset) rfl]
    simp only [Pi.div_apply]
    field_simp
  have U := g.flat_translate hx₀ hr.1 hx hx (by simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := l))) row
  have V := g.flat_translate hx₀ (sub_pos.mpr hr.2) (hx.const_sub 1) (hx.const_sub 1)
    (by simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := l))) (level-row)
  have W := g.flat_translate hx₀ hs.1 hy hY (by simpa only [← neg_div,neg_sub,neg_zero] using v.neg) col
  have Z := g.flat_translate hx₀ (sub_pos.mpr hs.2) (hy.const_sub 1) (hY.const_sub 1)
    (by simpa only [sub_sub_sub_cancel_left] using v) (level-col)
  exact (((U.add V).add ((W.add Z).scale (-1))).scale (1/2)).add
    (flat_const (fun n => (P n).center+log (P n).t))

variable [l.IsCountablyGenerated] {p : ι → Node}

theorem Regime.local_zero (g : Regime l p C S R a θ) (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun n => field (p n).base (p n).line (p n).t θ [] (x n)) l (𝓝 (exp (a-1/3)*AiryEquation.value a)) := by
  simpa using g.offset_limit hx []

theorem Regime.local_positive (g : Regime l p C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a) :
    ∀ᶠ n in l, 0 < field (p n).base (p n).line (p n).t θ [] (x n) :=
  (g.local_zero hx).eventually_const_lt (mul_pos (exp_pos _) ha)

theorem Regime.local_quot (g : Regime l p C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a)
    (m : List (Path l)) :
    Tendsto (fun n => ratio (p n).base (p n).line (p n).t θ (m.map (fun d => d.vec n)) (x n)) l
      (𝓝 ((m.map (fun d => d.limit C S R)).prod * U AiryEquation.value m.length a)) := by
  have b := (g.offset_limit hx m).div (g.local_zero hx) (mul_pos (exp_pos _) ha).ne'
  rw [mul_div_assoc,mul_div_mul_left _ _ (exp_pos _).ne'] at b
  exact b

theorem Regime.local_first (g : Regime l p C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a)
    (d : Path l) :
    Tendsto (fun n => D ((p n).logArc θ) (d.vec n) (x n)) l
      (𝓝 (d.limit C S R * deriv airyLog a)) := by
  have u := g.local_quot hx ha [d]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at u
  unfold airyLog
  rw [(AngleLogTilt.first airy_regular ha.ne').deriv]
  apply u.congr'
  filter_upwards [g.local_positive hx ha] with n hn
  exact ((Node.arc (g.inside n) (g.pos n) g.arc g.small).first hn.ne' (d.vec n)).deriv.symm

theorem Regime.local_second (g : Regime l p C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a)
    (d e : Path l) :
    Tendsto (fun n => D (D ((p n).logArc θ) (d.vec n)) (e.vec n) (x n)) l
      (𝓝 (d.limit C S R * e.limit C S R * deriv (deriv airyLog) a)) := by
  have u := (g.local_quot hx ha [e,d]).sub ((g.local_quot hx ha [d]).mul (g.local_quot hx ha [e]))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil] at u
  unfold airyLog
  rw [(AngleLogTilt.second airy_regular ha.ne').deriv]
  convert! u.congr' (f₂ := fun n => D (D ((p n).logArc θ) (d.vec n)) (e.vec n) (x n)) ?_ using 2
  · norm_num
    ring
  filter_upwards [g.local_positive hx ha] with n hn
  exact ((Node.arc (g.inside n) (g.pos n) g.arc g.small).second hn.ne'
    (d.vec n) (e.vec n)).deriv.symm

theorem Regime.local_third (g : Regime l p C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a)
    (d e f : Path l) :
    Tendsto (fun n => D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) (x n)) l
      (𝓝 (d.limit C S R * e.limit C S R * f.limit C S R * deriv (deriv (deriv airyLog)) a)) := by
  have b := (g.local_quot hx ha [f,e,d]).sub ((g.local_quot hx ha [e,d]).mul (g.local_quot hx ha [f]))
  have x₁ := (g.local_quot hx ha [f,d]).sub ((g.local_quot hx ha [d]).mul (g.local_quot hx ha [f]))
  have y := (g.local_quot hx ha [f,e]).sub ((g.local_quot hx ha [e]).mul (g.local_quot hx ha [f]))
  have u := b.sub ((x₁.mul (g.local_quot hx ha [e])).add ((g.local_quot hx ha [d]).mul y))
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.length_cons,List.length_nil] at u
  unfold airyLog
  rw [(AngleLogTilt.third airy_regular ha.ne').deriv]
  convert! u.congr' (f₂ := fun n =>
    D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) (x n)) ?_ using 2
  · norm_num
    ring
  filter_upwards [g.local_positive hx ha] with n hn
  exact ((Node.arc (g.inside n) (g.pos n) g.arc g.small).third hn.ne'
    (d.vec n) (e.vec n) (f.vec n)).deriv.symm

theorem Regime.local_regular (g : Regime l P C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a) :
    ∀ᶠ n in l, (P n).regular θ (x n) ∧ 0 < (P n).model θ (x n) := by
  filter_upwards [g.local_positive hx ha,(g.correction_shift hx).valid] with n h k
  refine ⟨⟨h.ne',by simpa only [Expansion.translate,add_zero] using k⟩,?_⟩
  rw [Node.factorization (g.inside n) (g.pos n)]
  exact mul_pos (exp_pos _) (mul_pos (mul_pos (exp_pos _) (g.pos n)) h)

theorem Regime.local_full_limits (g : Regime l P C S R a θ) (hx : Tendsto x l (𝓝 0)) (ha : 0 < AiryEquation.value a)
    (d e f : Path l) :
    Tendsto (fun n => D ((P n).full θ) (d.vec n) (x n)) l
      (𝓝 (d.limit C S R * deriv airyLog a)) ∧
    Tendsto (fun n => D (D ((P n).full θ) (d.vec n)) (e.vec n) (x n)) l
      (𝓝 (d.limit C S R * e.limit C S R * deriv (deriv airyLog) a)) ∧
    Tendsto (fun n => D (D (D ((P n).full θ) (d.vec n)) (e.vec n)) (f.vec n) (x n)) l
      (𝓝 (d.limit C S R * e.limit C S R * f.limit C S R * deriv (deriv (deriv airyLog)) a)) := by
  have v := g.correction_shift hx
  refine ⟨?_,?_,?_⟩
  · have u := (g.local_first hx ha d).add (v.one d)
    simp only [Expansion.translate,add_zero] at u
    apply u.congr'
    filter_upwards [g.local_regular hx ha] with n hn
    exact ((g.active n).first hn.1 (d.vec n)).deriv.symm
  · have u := (g.local_second hx ha d e).add (v.two d e)
    simp only [Expansion.translate,add_zero] at u
    apply u.congr'
    filter_upwards [g.local_regular hx ha] with n hn
    exact ((g.active n).second hn.1 (d.vec n) (e.vec n)).deriv.symm
  have u := (g.local_third hx ha d e f).add (v.three d e f)
  simp only [Expansion.translate,add_zero] at u
  apply u.congr'
  filter_upwards [g.local_regular hx ha] with n hn
  exact ((g.active n).third hn.1 (d.vec n) (e.vec n) (f.vec n)).deriv.symm

end ArcDifferential
