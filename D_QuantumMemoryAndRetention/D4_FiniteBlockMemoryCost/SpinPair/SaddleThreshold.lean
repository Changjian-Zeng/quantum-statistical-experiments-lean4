import SaddleCoordinates

noncomputable section
namespace SaddleResponse
open Real AngleContact Set
open ArcDifferential (Parameters direction crossDir ei ej)
set_option maxHeartbeats 1900000

structure Threshold (δ E ε d L a A : ℝ) : Prop where
  size : 1 ≤ L
  loss : 1 ≤ d
  spread : ε ≤ δ^2
  positive : 0 < a
  radius : 0 < A
  slope : 1 ≤ a*A
  overlap : 1 < δ*A^3
  step : 4*d ≤ δ*L^2
  tail : 32*E < min 1 (min (δ^2/2) δ)*L^3

variable {c s r H y δ E ε d L a A gap : ℝ}

theorem Coordinates.threshold (h : Coordinates c s r H y)
    (hd : 0 < δ) (he : 0 < E) (cube : L^3 = H) (t : Threshold δ E ε d L a A)
    (lower : a ≤ √(q c s r*B c s r))
    (small : Y c s r-y ≤ AngleSaddle.k c s r/(4*(1+beta c s r)^2))
    (close : Y c s r-y < δ) (far : A ≤ L*√(Y c s r-y))
    (decay : gap ≤ δ*d*(a*√(Y c s r-y))/2) :
    Scale δ E ε gap d h.data r ∧ h.data.t ≤ 1/L ∧ a*√(Y c s r-y) ≤ h.data.loss := by
  have hl := zero_lt_one.trans_le t.size
  have u := zero_lt_one.trans_le t.loss
  have b := t.positive
  have v : a*√(Y c s r-y) ≤ h.data.loss := by
    apply le_trans _ (h.loss_bounds small).1
    rw [speed,sqrt_mul (mul_pos (q_pos h.inside) (B_pos h.inside)).le]
    exact mul_le_mul_of_nonneg_right lower (sqrt_nonneg _)
  have l : 1 ≤ L*h.data.loss := by
    apply t.slope.trans
    calc
      _ ≤ a * (L * √(Y c s r-y)) := mul_le_mul_of_nonneg_left far b.le
      _ = L * (a * √(Y c s r-y)) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left v hl.le
  have e : L^3 = h.data.H := cube
  refine ⟨⟨h.near close ?_,t.loss,t.spread,h.data.unit_bound t.size e l,?_,?_,?_⟩,
    h.data.time_bound hl e l,v⟩
  · rw [← cube,← mul_pow]
    exact t.overlap.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.radius.le far _) hd.le)
  · rw [div_le_iff₀ (mul_pos h.data.large h.data.loss_pos)]
    apply t.step.trans
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [← e,show L^3*h.data.loss=L^2*(L*h.data.loss) by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) l
  · rw [← e]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ 32*E)
      (pow_le_one₀ h.data.loss_pos.le h.data.le_one)).trans_lt t.tail
  exact decay.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (by positivity)) (by norm_num))

variable {I : Type} {K T : Set Parameters} {p : Data} {w k i j : ℝ} {u v : I → ℝ}

def Triples (K T : Set Parameters) (c s r H k d w : ℝ) (u v : I → ℝ) : Prop :=
  (∀ i, let V := direction H k u v i d
        ((c,s,r,0),V,ei,ej) ∈ K ∧ ((c,s,r,0),ei,V,ej) ∈ K ∧
        ((c,s,r,0),ej,V,ei) ∈ K ∧ ((c,s,r,0),ei,ej,V) ∈ K) ∧
  (∀ i j, let V := crossDir u v i j w
          ((c,s,r,0),ei,V,ej) ∈ T ∧ ((c,s,r,0),ej,V,ei) ∈ T)

theorem Data.location (p : Data) (hL : 0 < L) (small : p.t ≤ 1/L)
    (h : |k-p.H|+1 < δ*L) (x : |i-p.H*p.x|+1 < δ*L) (y : |j-p.H*p.y|+1 < δ*L) :
    ‖p.loc k i j‖+p.t < δ := by
  have f {z : ℝ} (a : |z|+1 < δ*L) : |z*p.t| < δ-p.t := by
    rw [lt_sub_iff_add_lt,abs_mul,abs_of_pos p.pos,← add_one_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (by positivity))
    rw [mul_one_div,div_lt_iff₀ hL]
    exact a
  rw [← lt_sub_iff_add_lt,loc,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,max_lt_iff,max_lt_iff]
  exact ⟨f h,f x,f y⟩

theorem Coordinates.corners (h : Coordinates c s r H y) (hL : 0 < L)
    (small : h.data.t ≤ 1/L) (hi : i = H*X r) (hj : j = H*y)
    (width : 2 < δ*L) (height : |k-H|+1 < δ*L)
    (row : ∀ z, |u z|+2 < δ*L) (col : ∀ z, |v z|+2 < δ*L)
    (shifts : Triples K T c s r H k d w u v) :
    Corners δ K T h.data r k u v (i-1) (j-1) d w := by
  have near {a : ℝ} : |a-1-a|+1 < δ*L := by
    rw [show a-1-a = -1 by ring]
    norm_num
    exact width
  have move {a b : ℝ} (e : |b|+2 < δ*L) : |a-1+b-a|+1 < δ*L := by
    rw [show a-1+b-a = b-1 by ring]
    have t := abs_sub b 1
    rw [abs_one] at t
    linarith only [t,e]
  rw [hi,hj]
  refine ⟨h.data.location hL small ?_ near near,?_,shifts.1,shifts.2⟩
  · rw [sub_self,abs_zero]
    linarith
  exact fun z => h.data.location hL small height (move (row z)) (move (col z))

end SaddleResponse

