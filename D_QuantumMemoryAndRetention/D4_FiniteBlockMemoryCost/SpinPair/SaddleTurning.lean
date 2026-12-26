import SaddleScales

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Parameters Node)
set_option maxHeartbeats 1950000

variable {U A ν ρ δ E η H d ε gap L S c s r y : ℝ}

def chart (c s r H y L : ℝ) : Node :=
  ⟨c,s,r,dilation c s r/L,H,y⟩

theorem chart_offset (e : L^3 = H) (h : 0 < L) :
    (chart c s r H y L).offset = dilation c s r * B c s r * (L^2*(Y c s r-y)) := by
  rw [← e]
  simp only [chart,Node.offset,AngleShift.arg]
  field_simp

theorem Small.offset (h : Small U A ν ρ δ E η) (u : 1 ≤ U) (nu : 0 < ν)
    (b : Band U c s r) (hl : 0 < L) (cube : L^3 = H)
    (hs : 0 ≤ S) (lower : ν*S ≤ Y c s r-y+η/L^2) (upper : Y c s r-y ≤ A^2*(1/L)^2) :
    (chart c s r H y L).offset ∈ Icc (-ρ) (U*A^2) := by
  rw [chart_offset cube hl]
  have a := mul_pos (dilation_pos b.inside) (B_pos b.inside)
  have z := h.positive
  have v := zero_lt_one.trans_le u
  have low : -η ≤ L^2*(Y c s r-y) := by
    have p := (mul_nonneg nu.le hs).trans lower
    field_simp at p
    linarith only [p]
  have high : L^2*(Y c s r-y) ≤ A^2 := by
    field_simp at upper
    linarith only [upper]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left low a.le)
    rw [mul_neg,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right b.ratio z.le).trans h.left
  exact (mul_le_mul_of_nonneg_left high a.le).trans
    (mul_le_mul_of_nonneg_right b.ratio (sq_nonneg _))

theorem Small.turn (h : Small U A ν ρ δ E η) (u : 1 ≤ U) (nu : 0 < ν)
    (b : Band U c s r) (he : 0 < E) (s₀ : Size η L d ε)
    (cube : L^3 = H) (hy : y ∈ Icc (0:ℝ) 1)
    (lower : ν*S ≤ Y c s r-y+η/L^2) (upper : Y c s r-y ≤ A^2*(1/L)^2)
    (cost : gap ≤ η*d*√(1/L^2+S)) :
    ArcDifferential.Scale δ E ε gap d (chart c s r H y L) := by
  let t := dilation c s r/L
  have a := s₀.positive
  have v := zero_lt_one.trans_le u
  have p := zero_lt_one.trans_le s₀.loss
  have k := h.positive
  have w := k.trans (h.time u)
  have g := dilation_pos b.inside
  have t₀ : 0 < t := div_pos g a
  have t₁ : t < U*η := by
    rw [show t = dilation c s r*(1/L) by unfold t; ring]
    exact (mul_le_mul_of_nonneg_right b.size (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left s₀.time v)
  have t₂ : t ≤ 1 := t₁.le.trans (by
    have j := mul_le_mul_of_nonneg_left h.lower v.le
    rwa [mul_one_div,div_self v.ne'] at j)
  have q₀ := q_pos b.inside
  refine ⟨⟨t₀,t₁.trans h.right,hy,?_⟩,s₀.loss,s₀.width.trans h.width,t₂,?_,?_,?_⟩
  · simp only [chart,← cube,div_pow]
    field_simp
    exact dilation_eq b.inside
  · change 4*(d*t)*t ≤ δ
    have v₀ : d*t ≤ η*U := by
      apply (mul_le_mul_of_nonneg_right s₀.step t₀.le).trans
      rw [mul_assoc,show L*t = dilation c s r by unfold t; field_simp]
      exact mul_le_mul_of_nonneg_left b.size k.le
    apply (mul_le_of_le_one_right (by positivity) t₂).trans
    refine (mul_le_mul_of_nonneg_left v₀ (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ u (by decide)) (by positivity)).trans h.step
  · change 32*E*q c s r^3*t < _
    apply lt_of_le_of_lt _ h.tail
    rw [show 32*E*U^4*η=32*E*U^3*(U*η) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q₀.le b.cubic 3)
      (by positivity)) t₁.le t₀.le (by positivity)
  apply (h.rate nu p (by positivity) lower upper (by rw [div_pow,one_pow]) cost).trans
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right b.angle a.le) (by positivity)) (by norm_num)

variable {I : Type} {K T : Set Parameters} {w k i j : ℝ} {u v : I → ℝ}

theorem extend_mem {z : ℝ} {V : ArcDifferential.Coord × ArcDifferential.Coord × ArcDifferential.Coord}
    {M : ℝ} (hz : z ∈ Icc (-ρ) M) (p : ((c,s,r,0),V) ∈ K) :
    ((c,s,r,z),V) ∈ extend K ρ M :=
  ⟨(_,z),⟨p,hz⟩,rfl⟩

theorem Small.corners (h : Small U A ν ρ δ E η)
    (b : Band U c s r) (s₀ : Size η L d ε) (hi : i = H*X r) (hj : j = H*y)
    (height : |k-H|+1 < η*L) (row : ∀ z, |u z|+2 < η*L) (col : ∀ z, |v z|+2 < η*L)
    (shifts : Triples K T c s r H k d w u v)
    (hz : (chart c s r H y L).offset ∈ Icc (-ρ) (U*A^2)) :
    ArcDifferential.Corners δ (extend K ρ (U*A^2)) (extend T ρ (U*A^2))
      (chart c s r H y L) k u v (i-1) (j-1) d w := by
  let p := chart c s r H y L
  have a := s₀.positive
  have q := h.positive
  have g := dilation_pos b.inside
  have t : 0 < p.t := div_pos g a
  have f {z : ℝ} (l : |z|+1 < η*L) : |z*p.t| < δ-p.t := by
    rw [lt_sub_iff_add_lt,abs_mul,abs_of_pos t,← add_one_mul]
    refine (mul_lt_mul_of_pos_right l t).trans_le ?_
    rw [mul_assoc,show L*p.t = dilation c s r by simp [p,chart,mul_div_cancel₀ _ a.ne']]
    exact (mul_le_mul_of_nonneg_left b.size q.le).trans ((mul_comm η U).le.trans h.right.le)
  have near {a : ℝ} : |a-1-a|+1 < η*L := by
    rw [show a-1-a = -1 by ring]
    norm_num
    exact s₀.high
  have move {a b : ℝ} (e : |b|+2 < η*L) : |a-1+b-a|+1 < η*L := by
    rw [show a-1+b-a = b-1 by ring]
    have w₀ := abs_sub b 1
    rw [abs_one] at w₀
    linarith only [w₀,e]
  have loc {k x z : ℝ} (l : |k-H|+1 < η*L) (m : |x-H*X r|+1 < η*L)
      (n : |z-H*y|+1 < η*L) : ‖p.loc k x z‖ + p.t < δ := by
    rw [← lt_sub_iff_add_lt,Node.loc,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      Real.norm_eq_abs,max_lt_iff,max_lt_iff]
    exact ⟨f l,f m,f n⟩
  rw [hi,hj]
  refine ⟨loc ?_ near near,fun z => loc height (move (row z)) (move (col z)),?_,?_⟩
  · change |H-H|+1 < η*L
    rw [sub_self,abs_zero]
    linarith only [s₀.high]
  · intro z
    obtain ⟨j₁,j₂,j₃,j₄⟩ := shifts.1 z
    exact ⟨extend_mem hz j₁,extend_mem hz j₂,extend_mem hz j₃,extend_mem hz j₄⟩
  intro z z'
  exact ⟨extend_mem hz (shifts.2 z z').1,extend_mem hz (shifts.2 z z').2⟩

end SaddleResponse

