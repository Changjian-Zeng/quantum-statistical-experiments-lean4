import SaddleThreshold

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Parameters forward admissible)
set_option maxHeartbeats 1800000

def dilation (c s r : ℝ) := (q c s r)⁻¹ ^ (1/3:ℝ)

def reach (c s r : ℝ) := AngleSaddle.k c s r / (4*(1+beta c s r)^2)

structure Band (U c s r : ℝ) : Prop where
  inside : Interior c s r
  lower : 1/U ≤ √(q c s r * B c s r)
  angle : 1/U ≤ dilation c s r
  size : dilation c s r ≤ U
  ratio : dilation c s r * B c s r ≤ U
  cubic : q c s r ≤ U
  reach : 1/U ≤ SaddleResponse.reach c s r

theorem dilation_pos {c s r : ℝ} (h : Interior c s r) : 0 < dilation c s r :=
  Real.rpow_pos_of_pos (inv_pos.mpr (q_pos h)) _

theorem dilation_eq {c s r : ℝ} (h : Interior c s r) : q c s r * dilation c s r ^ 3 = 1 := by
  rw [dilation,← Real.rpow_mul_natCast (inv_pos.mpr (q_pos h)).le]
  norm_num [mul_inv_cancel₀ (q_pos h).ne']

theorem bounded {K : Set Parameters} (hk : IsCompact K)
    (ok : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ v ∈ K, Band U v.1.1 v.1.2.1 v.1.2.2.1 := by
  by_contra! h
  let u := fun n : ℕ => (n:ℝ)+1
  choose v mem bad using fun n => h (u n) (by unfold u; linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨w,hw,φ,hφ,qw⟩ := hk.tendsto_subseq mem
  have hu : Tendsto (u ∘ φ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have hi := hu.inv_tendsto_atTop
  have a := qw.fst_nhds.fst_nhds
  have b := qw.fst_nhds.snd_nhds.fst_nhds
  have c := qw.fst_nhds.snd_nhds.snd_nhds.fst_nhds
  have e := ok w hw
  have f := AngleCenter.q_limit e a b c
  have g := AngleCenter.B_limit e a b c
  have d := (f.inv₀ (q_pos e).ne').rpow_const (p := (1/3:ℝ))
    (Or.inl (inv_pos.mpr (q_pos e)).ne')
  have l := (b.mul a).mul (c.div ((c.pow 2).const_add 1) (den_pos _).ne')
  have m := (a.mul c).div (b.sub (a.mul c)) e.minus.ne'
  have t : 0 < 1 + beta w.1.1 w.1.2.1 w.1.2.2.1 :=
    add_pos one_pos (div_pos (mul_pos e.left e.radius) e.minus)
  have s := l.div (((m.const_add 1).pow 2).const_mul 4) (by
    change 4*(1+beta w.1.1 w.1.2.1 w.1.2.2.1)^2 ≠ 0
    positivity)
  have r : 0 < reach w.1.1 w.1.2.1 w.1.2.2.1 :=
    div_pos (AngleSaddle.k_pos e) (by positivity)
  have surpass {f : ℕ → ℝ} {a : ℝ} (y : Tendsto f atTop (𝓝 a)) :
      ∀ᶠ n in atTop, f n < (u ∘ φ) n := by
    filter_upwards [y.eventually_lt_const (lt_add_one a),
      hu.eventually (eventually_ge_atTop (a+1))] with n x y
    exact x.trans_le y
  obtain ⟨n,x,y,z,i,j,k⟩ :=
    ((hi.eventually_lt (f.mul g).sqrt (sqrt_pos.mpr (mul_pos (q_pos e) (B_pos e)))).and
    ((hi.eventually_lt d (dilation_pos e)).and ((surpass d).and
    ((surpass (d.mul g)).and ((surpass f).and (hi.eventually_lt s r)))))).exists
  rw [Pi.inv_apply,← one_div] at x y k
  exact bad (φ n) ⟨ok _ (mem _),x.le,y.le,z.le,i.le,j.le,k.le⟩

def extend (K : Set Parameters) (ρ M : ℝ) : Set Parameters :=
  (fun z : Parameters × ℝ => ((z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.2),z.1.2)) ''
    (K ×ˢ Icc (-ρ) M)

theorem extend_compact {K : Set Parameters} (hk : IsCompact K) (ρ M : ℝ) :
    IsCompact (extend K ρ M) :=
  (hk.prod isCompact_Icc).image (by fun_prop)

theorem extend_interior {K : Set Parameters}
    (ok : ∀ v ∈ K, Interior v.1.1 v.1.2.1 v.1.2.2.1) (ρ M : ℝ) :
    ∀ v ∈ extend K ρ M, admissible ρ M v := by
  rintro _ ⟨⟨w,t⟩,h,rfl⟩
  exact ⟨ok w h.1,h.2⟩

theorem extend_forward {K : Set Parameters} (ok : ∀ v ∈ K, forward v) (ρ M : ℝ) :
    ∀ v ∈ extend K ρ M, forward v := by
  rintro _ ⟨⟨w,t⟩,h,rfl⟩
  exact ok w h.1

end SaddleResponse

