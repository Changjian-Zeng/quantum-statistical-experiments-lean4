import ArcInteger

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact AngleLocal AngleArc AngleCircle AngleGap AngleMerge
set_option maxHeartbeats 2100000

variable {ι : Type*} {l : Filter ι} {P : ι → Node} {C S R a θ : ℝ} {z : ι → Index}

theorem Regime.curvature (g : Regime l P C S R a θ) (hz : Indices l P z) :
    Tendsto (fun n => curve (P n).c (P n).s (P n).radius (z n).N (z n).j * (P n).t^2)
      l (𝓝 2) := by
  obtain ⟨_,_,h,_,_⟩ := AngleShift.limits g.base (Eventually.of_forall g.inside)
    g.hc g.hs g.hr g.ht (Eventually.of_forall g.pos) (Eventually.of_forall g.eq) g.arg
  have hw : Tendsto (fun n => (P n).radius) l (𝓝 R) := by
    have hy := g.hr.mul ((Real.continuous_exp.tendsto _).comp g.ht.neg)
    rw [neg_zero,exp_zero,mul_one] at hy
    exact hy
  have f := (g.hs.mul hw).div (g.hc.add (g.hs.mul hw)) g.base.plus.ne'
  have k := (g.hc.mul hw).div (g.hs.sub (g.hc.mul hw)) g.base.minus.ne'
  have b : Tendsto (fun n => AngleContact.P (P n).c (P n).s (P n).radius) l
      (𝓝 (AngleContact.P C S R)) := f.mul (f.const_sub 1)
  have c : Tendsto (fun n => Q (P n).c (P n).s (P n).radius) l
      (𝓝 (Q C S R)) := k.mul (k.const_add 1)
  have u := hz.close.fst_nhds
  have v := hz.close.snd_nhds.snd_nhds
  have e := h.add ((((u.sub v).mul b).sub (v.mul c)).mul g.ht)
  simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,Index.place,Node.loc] at e
  apply e.congr'
  filter_upwards with n
  have w : Interior (P n).c (P n).s (P n).radius := AngleBridge.inside (g.inside n) (g.pos n)
  change (P n).H*d₂ (P n).c (P n).s (P n).y (P n).radius*(P n).t^2 + _ = _
  rw [curve,Nat.cast_sub (z n).side,d₂,AngleContact.P_eq w,Q_eq w,bend,bend,sub_eq_add_neg]
  ring

variable [l.IsCountablyGenerated]

theorem Regime.integer_good (g : Regime l P C S R a θ) (hz : Indices l P z)
    (ha : 0 < AiryEquation.value a) :
    ∃ d > 0, ∃ m > 0, ∀ᶠ n in l,
      good (P n).c (P n).s (P n).radius θ d m 1 (z n).N (z n).i (z n).j := by
  obtain ⟨cube,hx,hy,_⟩ := g.integer_scales hz
  obtain ⟨u,hu,ux⟩ := margins (X_range g.base.radius).1 (X_range g.base.radius).2 hx
  obtain ⟨v,hv,vy⟩ := margins (Y_range g.base).1 (Y_range g.base).2 hy
  let A := max 1 (1/q C S R + 1)
  let d := min u v
  have hd : 0 < d := lt_min hu hv
  have A1 : 1 ≤ A := le_max_left _ _
  have ap : 0 < A := zero_lt_one.trans_le A1
  have prod : Tendsto (fun n => ((z n).N:ℝ)*(P n).t) l atTop := by
    apply grow (one_div_pos.mpr (q_pos g.base)) g.ht
    exact cube.congr' (Eventually.of_forall fun _ => by ring)
  have nat : Tendsto (fun n => ((z n).N:ℝ)) l atTop := by
    apply tendsto_atTop_mono' l _ prod
    filter_upwards [g.ht.eventually (ge_mem_nhds zero_lt_one)] with n e
    exact mul_le_of_le_one_right (by positivity) e
  have hh := cube.eventually (ge_mem_nhds (show 1/q C S R < A from
    (lt_add_one _).trans_le (le_max_right _ _)))
  have big := ((tendsto_pow_atTop (show (3:ℕ) ≠ 0 by decide)).comp nat).eventually
    (eventually_ge_atTop (2*AngleTail.scale (constant (1/A^2) θ) 1))
  let b := exp (a-1/3)*AiryEquation.value a
  have hb : 0 < b := mul_pos (exp_pos _) ha
  have cv := (g.curvature hz).eventually (le_mem_nhds (show (1:ℝ)<2 by norm_num))
  refine ⟨d,hd,1/A^2,by positivity,?_⟩
  filter_upwards [ux,vy,cv,big,hh,(g.integer_limit hz).eventually (le_mem_nhds (half_lt_self hb)),
    prod.eventually (eventually_ge_atTop (1/(b/2))),nat.eventually (eventually_gt_atTop 0)]
    with n x y cur k m low w t
  have gx := (min_le_left u v).trans x.1
  have gy := (min_le_right u v).trans y.1
  have tx := (min_le_left u v).trans x.2
  have ty := (min_le_right u v).trans y.2
  have hi : Interior (P n).c (P n).s (P n).radius := AngleBridge.inside (g.inside n) (g.pos n)
  refine pointwise hi g.arc g.small hd A1 (g.pos n) t ?_ ?_ ?_ ?_ m cur k ?_
  · exact (le_div_iff₀ t).mp gx
  · have j := (div_le_iff₀ t).mp (le_sub_comm.mp tx)
    unfold d
    linarith only [j]
  · exact (le_div_iff₀ t).mp gy
  · have j := (div_le_iff₀ t).mp (le_sub_comm.mp ty)
    unfold d
    linarith only [j]
  have cp : 0 < (z n).measure (P n) := center_pos hi.plus hi.minus _ _
  have lo := (le_div_iff₀ (mul_pos (g.pos n) cp)).mp low
  have j := (div_le_iff₀ (half_pos hb)).mp w
  change (z n).measure (P n) ≤ _ * (z n).integral (P n) θ
  linarith only [mul_le_mul_of_nonneg_right j cp.le,mul_le_mul_of_nonneg_left lo t.le]

def Index.accurate (z : Index) (p : Node) (θ C : ℝ) : Prop :=
  0 < z.entry p ∧ 0 < z.value p θ ∧
    |log (z.entry p)-log (z.value p θ)| ≤ C / p.H^3

theorem Regime.accurate (g : Regime l P C S R a θ) (hz : Indices l P z)
    (ha : 0 < AiryEquation.value a) :
    ∃ B > 0, ∀ᶠ n in l, (z n).accurate (P n) θ B := by
  obtain ⟨d,hd,m,_,u⟩ := g.integer_good hz ha
  have h := (g.integer_scales hz).2.2.2
  let E := 1/(8*d^3)+2*AngleTail.scale (constant m θ) 1
  have hp : 0 < E := by unfold E AngleTail.scale; positivity
  refine ⟨E*2^3,by positivity,?_⟩
  filter_upwards [u,h.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with n hn h₂
  have t := (g.active n).size
  have k : 0 < ((z n).N:ℝ) := by exact_mod_cast (z n).size
  refine ⟨hn.1,hn.2.1,hn.2.2.2.trans ?_⟩
  change E / ((z n).N:ℝ)^3 ≤ E*2^3/(P n).H^3
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.le ((div_lt_iff₀ k).mp h₂).le _) hp.le

end ArcDifferential

