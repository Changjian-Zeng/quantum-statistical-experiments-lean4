import SaddleInteger

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleLocal AngleArc AngleCircle AngleGap AngleMerge
open ArcDifferential (Index Coord field)
set_option maxHeartbeats 1800000

variable {ι : Type*} {l : Filter ι} {P : ι → Data} {C S R θ L : ℝ} {z : ι → Index}

theorem Contact.large (g : Contact l P C S R θ L) :
    Tendsto (fun n => (P n).H*(P n).t) l atTop ∧ Tendsto (fun n => (P n).H) l atTop := by
  have u := g.shape.vanishes.mul g.loss
  rw [zero_mul] at u
  have t : Tendsto (fun n => ((P n).H*(P n).t)⁻¹) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨u.congr' ?_,Eventually.of_forall fun n =>
      inv_pos.mpr (mul_pos (P n).large (P n).pos)⟩
    filter_upwards with n
    have a := (P n).large
    have b := (P n).pos
    rw [Data.mass]
    field_simp
  have v : Tendsto (fun n => (P n).H*(P n).t) l atTop := by
    simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp t
  refine ⟨v,tendsto_atTop_mono' l ?_ v⟩
  filter_upwards [g.shape.vanishes.eventually_lt_const zero_lt_one] with n e
  exact mul_le_of_le_one_right (P n).large.le e.le

variable [l.IsCountablyGenerated]

theorem Contact.zero (g : Contact l P C S R θ L) :
    Tendsto (fun n => field (P n).base (P n).line (P n).t θ [] 0) l
      (𝓝 ((gaussian 0 0).re/(2*π))) := by
  have a := (Complex.continuous_re.continuousAt.tendsto.comp (g.shape.moment 0)).div_const (2*π)
  apply a.congr'
  filter_upwards with n
  rw [Function.comp_apply,← Data.empty,Data.mixed_eq _ g.shape.cut g.small,Complex.ofReal_re,
    mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]

theorem Contact.anchored (g : Contact l P C S R θ L)
    (hz : ∀ᶠ n in l, Anchor (P n) (z n)) :
    ∃ d > 0, ∀ᶠ n in l,
      good (P n).c (P n).s (P n).R θ d 1 1 (z n).N (z n).i (z n).j := by
  obtain ⟨u,hu,ux⟩ := margins (X_range g.interior.radius).1 (X_range g.interior.radius).2 g.hx
  obtain ⟨v,hv,vy⟩ := margins (Y_range g.interior).1 (Y_range g.interior).2 g.hy
  let d := min u v
  have hd : 0 < d := lt_min hu hv
  let b := (gaussian 0 0).re/(2*π)
  have hb : 0 < b := div_pos gaussian_pos (by positivity)
  obtain ⟨prod,nat⟩ := g.large
  have big := ((tendsto_pow_atTop (show (3:ℕ) ≠ 0 by decide)).comp nat).eventually
    (eventually_ge_atTop (2*AngleTail.scale (constant 1 θ) 1))
  refine ⟨d,hd,?_⟩
  filter_upwards [hz,ux,vy,big,g.shape.scale.eventually_lt_const zero_lt_one,
    g.zero.eventually (le_mem_nhds (half_lt_self hb)),
    prod.eventually (eventually_ge_atTop (1/(b/2)))] with n hn x y k m low w
  have gx := (min_le_left u v).trans x.1
  have gy := (min_le_right u v).trans y.1
  have tx := (min_le_left u v).trans x.2
  have ty := (min_le_right u v).trans y.2
  have h := (P n).large
  have hi := (P n).inside
  have a : (1:ℝ) = 1/1^2 := by norm_num
  nth_rw 1 [a]
  refine pointwise hi g.shape.cut g.small hd le_rfl (P n).pos
    (by rw [← hn.height]; exact h) ?_ ?_ ?_ ?_ ?_ hn.curve_eq.ge ?_ ?_
  · rw [← hn.height,← hn.row,mul_comm d]
    exact mul_le_mul_of_nonneg_left gx h.le
  · rw [← hn.height,← hn.row,mul_comm d]
    linarith only [mul_le_mul_of_nonneg_left tx h.le]
  · rw [← hn.height,← hn.col,mul_comm d]
    exact mul_le_mul_of_nonneg_left gy h.le
  · rw [← hn.height,← hn.col,mul_comm d]
    linarith only [mul_le_mul_of_nonneg_left ty h.le]
  · rw [← hn.height]
    exact m.le
  · rw [← hn.height,← a]
    exact k
  have cp : 0 < (P n).measure (z n) := center_pos hi.plus hi.minus _ _
  rw [← hn.identity (g.active n)] at low
  have lo := (le_div_iff₀ (mul_pos (P n).pos cp)).mp low
  have j := (div_le_iff₀ (half_pos hb)).mp w
  change (P n).measure (z n) ≤ _ * (P n).integral (z n) θ
  rw [← hn.height]
  linarith only [mul_le_mul_of_nonneg_right j cp.le,mul_le_mul_of_nonneg_left lo h.le]

def Data.accurate (p : Data) (z : Index) (θ C : ℝ) : Prop :=
  0 < p.entry z ∧ 0 < p.value z θ ∧
    |log (p.entry z)-log (p.value z θ)| ≤ C / p.H^3

theorem Contact.accurate (g : Contact l P C S R θ L)
    (hz : Tendsto (fun n => (P n).place (z n)) l (𝓝 0)) :
    ∃ B > 0, ∀ᶠ n in l, (P n).accurate (z n) θ B := by
  obtain ⟨_,j⟩ := g.moved hz
  have h := g.valid hz
  obtain ⟨d,hd,k⟩ := j.anchored (z := z) (h.mono fun _ e => e.anchor)
  let E := 1/(8*d^3)+2*AngleTail.scale (constant 1 θ) 1
  have hp : 0 < E := by unfold E AngleTail.scale; positivity
  refine ⟨E*2^3,by positivity,?_⟩
  filter_upwards [h,k,(g.length_step hz).eventually_const_lt (show (1:ℝ)/2<1 by norm_num)]
    with n hn good low
  rw [hn.move] at good
  have t := (P n).large
  have a : 0 < ((z n).N:ℝ) := by exact_mod_cast (z n).size
  refine ⟨good.1,good.2.1,good.2.2.2.trans ?_⟩
  change E / ((z n).N:ℝ)^3 ≤ E*2^3/(P n).H^3
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply pow_le_pow_left₀ t.le
  rw [← ((P n).place_eq (z n)).1,Data.h_eq]
  linarith only [mul_le_mul_of_nonneg_left low.le t.le]

end SaddleResponse

