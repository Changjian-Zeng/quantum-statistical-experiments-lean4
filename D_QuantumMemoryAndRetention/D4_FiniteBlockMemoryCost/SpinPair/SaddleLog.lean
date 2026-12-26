import SaddleAsymptotic

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact
open ArcDifferential (Path Coord D)
set_option maxHeartbeats 2000000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ}

structure Jet (l : Filter ι) (p : ι → Data) (f g : ι → ℂ) : Prop where
  close : Close l p f g
  limits : ∃ a, Tendsto f l (𝓝 a) ∧ Tendsto g l (𝓝 a)

variable {f f' k k' : ι → ℂ}

theorem Jet.add (a : Jet l p f k) (b : Jet l p f' k') :
    Jet l p (fun n => f n + f' n) (fun n => k n + k' n) := by
  obtain ⟨_,a₁,a₂⟩ := a.limits
  obtain ⟨_,b₁,b₂⟩ := b.limits
  refine ⟨?_,_,a₁.add b₁,a₂.add b₂⟩
  have h := (show Tendsto _ l _ from a.close).add b.close
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  ring

theorem Jet.sub (a : Jet l p f k) (b : Jet l p f' k') :
    Jet l p (fun n => f n - f' n) (fun n => k n - k' n) := by
  obtain ⟨_,a₁,a₂⟩ := a.limits
  obtain ⟨_,b₁,b₂⟩ := b.limits
  refine ⟨?_,_,a₁.sub b₁,a₂.sub b₂⟩
  have h := (show Tendsto _ l _ from a.close).sub b.close
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  ring

theorem Jet.mul (a : Jet l p f k) (b : Jet l p f' k') :
    Jet l p (fun n => f n * f' n) (fun n => k n * k' n) := by
  obtain ⟨_,a₁,a₂⟩ := a.limits
  obtain ⟨_,b₁,b₂⟩ := b.limits
  refine ⟨?_,_,a₁.mul b₁,a₂.mul b₂⟩
  have h := ((show Tendsto _ l _ from a.close).mul b₁).add (a₂.mul b.close)
  rw [zero_mul,mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards with n
  ring

variable [l.IsCountablyGenerated]

theorem Contact.jet (g : Contact l p C S R θ L) (m : List (Path l)) :
    Jet l p (fun n => ((p n).quot θ (pathList m n):ℂ))
      (fun n => ((p n).product (pathList m n):ℂ) * (p n).ratio θ m.length) :=
  ⟨g.quot_close m,_,g.quot_limit m,(g.product m).ofReal.mul (g.shape.moment_ratio m.length)⟩

theorem Contact.first (g : Contact l p C S R θ L) (d : Path l) :
    Tendsto (fun n => D ((p n).logArc θ) (d.vec n) 0) l (𝓝 0) := by
  have u := Complex.continuous_re.continuousAt.tendsto.comp (g.quot_limit [d])
  norm_num [gaussian_one] at u
  apply u.congr'
  filter_upwards [g.nonzero] with n hn
  exact (((p n).arc g.shape.cut g.small).first hn (d.vec n)).deriv.symm

theorem Contact.second (g : Contact l p C S R θ L) (d e : Path l) :
    Tendsto (fun n => D (D ((p n).logArc θ) (d.vec n)) (e.vec n) 0) l
      (𝓝 (-(d.limit C S R * e.limit C S R))) := by
  have w := (g.quot_limit [e,d]).sub ((g.quot_limit [d]).mul (g.quot_limit [e]))
  have u := Complex.continuous_re.continuousAt.tendsto.comp w
  norm_num [gaussian_one,gaussian_two,gaussian_zero,neg_div,Function.comp_def] at u
  rw [mul_comm]
  apply u.congr'
  filter_upwards [g.nonzero] with n hn
  exact (((p n).arc g.shape.cut g.small).second hn (d.vec n) (e.vec n)).deriv.symm

theorem Contact.third_complex (g : Contact l p C S R θ L) (d e f : Path l) :
    Tendsto (fun n =>
      (D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) 0:ℂ) / ((p n).mass:ℂ)) l
      (𝓝 ((d.limit C S R:ℂ) * e.limit C S R * f.limit C S R * -((-2*q C S R:ℝ):ℂ))) := by
  have b := (g.jet [f,e,d]).sub ((g.jet [e,d]).mul (g.jet [f]))
  have x := (g.jet [f,d]).sub ((g.jet [d]).mul (g.jet [f]))
  have y := (g.jet [f,e]).sub ((g.jet [e]).mul (g.jet [f]))
  have u := b.sub ((x.mul (g.jet [e])).add ((g.jet [d]).mul y))
  have j := (show Tendsto _ l _ from u.close).add
    ((((g.coeff d).ofReal.mul (g.coeff e).ofReal).mul (g.coeff f).ofReal).mul g.shape.skew)
  rw [zero_add] at j
  apply j.congr'
  filter_upwards [g.nonzero] with n hn
  have w : D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) 0 = _ :=
    (((p n).arc g.shape.cut g.small).third hn (d.vec n) (e.vec n) (f.vec n)).deriv
  rw [w]
  simp only [Data.quot,Data.product,pathList,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,List.length_cons,List.length_nil,Data.thirdLog,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  norm_num
  ring

theorem Contact.third (g : Contact l p C S R θ L) (d e f : Path l) :
    Tendsto (fun n =>
      D (D (D ((p n).logArc θ) (d.vec n)) (e.vec n)) (f.vec n) 0 / (p n).mass) l
      (𝓝 (d.limit C S R * e.limit C S R * f.limit C S R * (2*q C S R))) := by
  have u := Complex.continuous_re.continuousAt.tendsto.comp (g.third_complex d e f)
  simpa [Function.comp_def,← Complex.ofReal_mul,← Complex.ofReal_neg] using u

end SaddleResponse

