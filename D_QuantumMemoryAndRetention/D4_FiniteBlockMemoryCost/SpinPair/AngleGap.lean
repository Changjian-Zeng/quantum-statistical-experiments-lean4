import GapBounds
import AngleShift
noncomputable section
namespace AngleGap
open Real Filter AngleContact AngleCircle AngleArc AngleMerge
open scoped Topology
set_option maxHeartbeats 1500000
variable {ι : Type*} {l : Filter ι}
  {c s r y t W : ι → ℝ} {N i j : ι → ℕ} {C S R b θ : ℝ}

theorem scaled (base : Interior C S R)
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (ht : Tendsto t l (𝓝 0))
    (eq : ∀ᶠ n in l, (N n:ℝ) * q (c n) (s n) (r n) * t n ^ 3 = 1) :
    Tendsto (fun n => (N n:ℝ)*t n^3) l (𝓝 (1 / q C S R)) ∧
    Tendsto (fun n => (N n:ℝ)*t n) l atTop ∧
    Tendsto (fun n => (N n:ℝ)) l atTop := by
  have hg : Tendsto (fun n => q (c n) (s n) (r n)) l (𝓝 (q C S R)) :=
    ((hs.mul hc).mul (hr.div ((hr.pow 2).const_add 1) (by positivity))).mul
      (hr.div ((hc.add (hs.mul hr)).mul (hs.sub (hc.mul hr)))
        (mul_pos base.plus base.minus).ne')
  have a := q_pos base
  have k := (tendsto_const_nhds (x := (1:ℝ))).div hg a.ne'
  have f : Tendsto (fun n => (N n:ℝ)*t n^3) l (𝓝 (1 / q C S R)) := by
    refine k.congr' ?_
    filter_upwards [eq,hg.eventually (lt_mem_nhds a)] with n e en
    exact (div_eq_iff en.ne').mpr (by linarith only [e])
  have j : Tendsto (fun n => (N n:ℝ)*t n) l atTop := by
    apply grow (t := t) (one_div_pos.mpr a) ht
    exact f.congr' (Eventually.of_forall fun _ => by ring)
  refine ⟨f,j,tendsto_atTop_mono' l ?_ j⟩
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n e
  exact mul_le_of_le_one_right (by positivity) e

theorem compare (base : Interior C S R) (ha : 0 < θ) (small : θ < π/2)
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hr : Tendsto r l (𝓝 R))
    (hy : Tendsto y l (𝓝 (Y C S R))) (ht : Tendsto t l (𝓝 0))
    (eq : ∀ᶠ n in l, (N n:ℝ)*q (c n) (s n) (r n)*t n^3 = 1)
    (hp : ∀ n, 0 < t n) (hw : ∀ n, Interior (c n) (s n) (W n))
    (ix : ∀ n, (i n:ℝ)=(N n:ℝ)*X (r n)) (jy : ∀ n, (j n:ℝ)=(N n:ℝ)*y n)
    (cv : ∀ᶠ n in l, 1 ≤ curve (c n) (s n) (W n) (N n) (j n) * t n^2)
    (hb : 0 < b)
    (lim : Tendsto (fun n => arc (c n) (s n) (W n) (N n) (i n) (j n) θ /
      (t n * center (c n) (s n) (W n) (N n) (j n))) l (𝓝 b)) :
    ∃ d > 0, ∃ m > 0, ∀ᶠ n in l,
      good (c n) (s n) (W n) θ d m 1 (N n) (i n) (j n) := by
  have hx : Tendsto (fun n => X (r n)) l (𝓝 (X R)) :=
    (hr.pow 2).div ((hr.pow 2).const_add 1) (by positivity)
  obtain ⟨u,hu,ux⟩ := margins (X_range base.radius).1 (X_range base.radius).2 hx
  obtain ⟨v,hv,vy⟩ := margins (Y_range base).1 (Y_range base).2 hy
  let A := max 1 (1/q C S R + 1)
  let d := min u v
  have hd : 0 < d := lt_min hu hv
  have A1 : 1 ≤ A := le_max_left _ _
  have ap : 0 < A := zero_lt_one.trans_le A1
  obtain ⟨cube,prod,nat⟩ := scaled base hc hs hr ht eq
  have hh := cube.eventually (ge_mem_nhds (show 1/q C S R < A from
    (lt_add_one _).trans_le (le_max_right _ _)))
  have big := ((tendsto_pow_atTop (show (3:ℕ) ≠ 0 by decide)).comp nat).eventually
    (eventually_ge_atTop (2*AngleTail.scale (constant (1/A^2) θ) 1))
  refine ⟨d,hd,1/A^2,by positivity,?_⟩
  filter_upwards [ux,vy,cv,big,hh,lim.eventually (le_mem_nhds (half_lt_self hb)),
    prod.eventually (eventually_ge_atTop (1/(b/2))),nat.eventually (eventually_gt_atTop 0)]
    with n x y' cur k m a w z
  have gx : d ≤ X (r n) := (min_le_left _ _).trans x.1
  have gy : d ≤ y n := (min_le_right _ _).trans y'.1
  have tx : d ≤ 1 - X (r n) := (min_le_left _ _).trans x.2
  have ty : d ≤ 1 - y n := (min_le_right _ _).trans y'.2
  refine pointwise (hw n) ha small hd A1 (hp n) z ?_ ?_ ?_ ?_ m cur k ?_
  · rw [ix, mul_comm d]
    exact mul_le_mul_of_nonneg_left gx z.le
  · rw [ix]
    nlinarith only [mul_le_mul_of_nonneg_left tx z.le]
  · rw [jy, mul_comm d]
    exact mul_le_mul_of_nonneg_left gy z.le
  · rw [jy]
    nlinarith only [mul_le_mul_of_nonneg_left ty z.le]
  have cp := center_pos (hw n).plus (hw n).minus (N n) (j n)
  have low := (le_div_iff₀ (mul_pos (hp n) cp)).mp a
  have g := (div_le_iff₀ (half_pos hb)).mp w
  linarith only [mul_le_mul_of_nonneg_right g cp.le, mul_le_mul_of_nonneg_left low z.le]

end AngleGap

