import SaddleCenter

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleCenter
open ArcDifferential (Coord Expansion row col level Path slope)
set_option maxHeartbeats 1500000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ}

theorem Contact.correction (g : Contact l p C S R θ L) :
    Correction l p (fun n => (p n).correction)
      (fun x => -slope C S R x / (2*q C S R)) := by
  have hx : Tendsto (fun n => X (p n).R) l (𝓝 (X R)) :=
    (g.hr.pow 2).div ((g.hr.pow 2).const_add 1) (den_pos _).ne'
  have hy := Y_limit g.hc g.hs g.hr
  have hr := X_range g.interior.radius
  have hs := Y_range g.interior
  have U := g.atom hr.1 g.hx hx g.horizontal row
  have V := g.atom (sub_pos.mpr hr.2) (g.hx.const_sub 1) (hx.const_sub 1)
    (U := -shiftX C S R)
    (by simpa only [sub_sub_sub_cancel_left,← neg_div,neg_sub] using g.horizontal.neg) (level-row)
  have W := g.atom hs.1 g.hy hy (U := -shiftY C S R)
    (by simpa only [← neg_div,neg_sub] using g.vertical.neg) col
  have Z := g.atom (sub_pos.mpr hs.2) (g.hy.const_sub 1) (hy.const_sub 1)
    (by simpa only [sub_sub_sub_cancel_left] using g.vertical) (level-col)
  have h := (((U.add V).add ((W.add Z).scale (-1))).scale (1/2)).add
    (const_expansion (fun n => (p n).center+log (p n).t))
  convert! h using 1
  funext x
  rw [ArcDifferential.slope,AngleDirectional.coefficient_eq g.interior]
  simp only [LinearMap.sub_apply,show level x = x.1 from rfl,show row x = x.2.1 from rfl,
    show col x = x.2.2 from rfl,shiftX,shiftY]
  have hq := q_pos g.interior
  have u := hr.1
  have v := hs.1
  have a := sub_pos.mpr hr.2
  have b := sub_pos.mpr hs.2
  field_simp
  ring

end SaddleResponse

