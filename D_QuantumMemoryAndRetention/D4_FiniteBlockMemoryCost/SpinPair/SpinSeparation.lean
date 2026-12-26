import SpinContact

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped Real Set Filter Topology
set_option maxHeartbeats 1000000

variable {p q c s u v ℓ a b r x y z δ κ τ ρ : ℝ} {n : ℕ}

theorem contact_loss_limit : Tendsto contactLoss atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have z : Tendsto (fun n : ℕ => 8*(log ((n:ℝ)+1)/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp g).const_mul 8)
  refine squeeze_zero' (Eventually.of_forall contact_loss_nonneg) ?_ z
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pp : 0 < (n:ℝ) := by linarith
  have hl := log_nonneg (show 1 ≤ (n:ℝ)+1 by linarith)
  rw [contactLoss,← mul_div_assoc,div_le_div_iff₀ pp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hp hl]

theorem contact_arc_continuous (c s : ℝ) : Continuous (contactArc c s) := by
  unfold contactArc
  fun_prop

theorem contact_center (hu : 0 < u) (hv : 0 < v) (e : u^2 + v^2 = 1) :
    contactArc c s (u^2) = (s*v-c*u)^2 := by
  rw [contactArc,show 1-u^2=v^2 by linarith,sqrt_sq hv.le,sqrt_sq hu.le]

/-- A uniform gap permits the same positive horizontal and vertical shifts. -/
theorem contact_shift (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2=1) (ht : 0 < τ) :
    ∃ χ : ℝ, 0 < χ ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ s^2 → 0 ≤ y → τ < contactArc c s x-y →
      x+χ ≤ s^2 ∧ y+χ ≤ contactArc c s (x+χ) := by
  have uc : UniformContinuousOn (contactArc c s) (Icc (0:ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (contact_arc_continuous c s).continuousOn
  obtain ⟨d,hd,bound⟩ := Metric.uniformContinuousOn_iff.mp uc (τ/2) (by positivity)
  let χ := min (d/2) (τ/2)
  have hp : 0 < χ := lt_min (by positivity) (by positivity)
  have small : χ < d := (min_le_left _ _).trans_lt (by linarith)
  have tiny : χ ≤ τ/2 := min_le_right _ _
  have one : s^2 ≤ 1 := by nlinarith only [unit,sq_nonneg c]
  have edge : contactArc c s (s^2) = 0 := by
    rw [contactArc,show 1-s^2=c^2 by linarith,sqrt_sq hc.le,sqrt_sq hs.le,
      mul_comm s c,sub_self,zero_pow (by decide : 2 ≠ 0)]
  refine ⟨χ,hp,?_⟩
  intro x y lo hi hy sep
  have step (v : ℝ) (hv : x ≤ v) (hv' : v ≤ s^2) (walk : v ≤ x+χ) :
      contactArc c s x - contactArc c s v < τ/2 := by
    have m := bound x ⟨lo,hi.trans one⟩ v ⟨lo.trans hv,hv'.trans one⟩
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at m
    exact (le_abs_self _).trans_lt m
  have inside : x+χ ≤ s^2 := by
    by_contra! h
    linarith only [step _ hi le_rfl h.le,sep,hy,edge,ht]
  exact ⟨inside,by linarith only [step _ (by linarith) inside le_rfl,tiny,sep]⟩

theorem contact_parameters (a b : ℝ) (hk : 0 < κ)
    (hr : 0 < r) (hr' : r < 1/2) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < ρ/2 ∧ (a+b)*τ/κ < ρ/2 ∧
      τ + τ/(a+b) < ρ^2/4 ∧ τ + τ/(a+b) < κ*spinSlope r*η^2 := by
  have h := spin_slope_pos hr hr'
  have t : Tendsto (fun w : ℝ => w) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have f : Tendsto (fun w : ℝ => w+w/(a+b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using t.add (t.div_const (a+b))
  have g : Tendsto (fun w : ℝ => (a+b)*w/κ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (t.const_mul (a+b)).div_const κ
  have z : ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), 0 < w := self_mem_nhdsWithin
  exact (z.and ((t.eventually_lt_const (by positivity : 0 < ρ/2)).and
    ((g.eventually_lt_const (by positivity : 0 < ρ/2)).and
      ((f.eventually_lt_const (by positivity : 0 < ρ^2/4)).and
        (f.eventually_lt_const (by positivity : 0 < κ*spinSlope r*η^2)))))).exists

/-- Outside any prescribed neighborhood of the contact triple, both
coordinates admit a common increase independent of the block and its degree. -/
theorem retained_separation
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2 = 1)
    (h : arcTie p q c s u v ℓ a b r) (hρ : 0 < ρ) :
    ∃ χ : ℝ, 0 < χ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (k : Block n) (i j : Level (n:=n) k),
      retained p (bandLevel p q s a b r ℓ) (place k i) →
      retained q (bandLevel p q s a b r ℓ) (place k j) →
      let z := blockFraction (n:=n) k
      let x := levelFraction k i
      let y := levelFraction k j
      (ρ ≤ |z-r| ∨ ρ ≤ |x-u^2| ∨ ρ ≤ |y-(s*v-c*u)^2|) →
      x+χ ≤ s^2 ∧ y+χ ≤ contactArc c s (x+χ) := by
  have htie := h
  obtain ⟨hu,hu',hv,uv,_,_,ha,hb,hr,hr',_⟩ := htie
  have sr := spin_slope_pos hr hr'
  have hk := contact_floor_pos ha hb hr'
  have hu₂ := sub_pos.mpr ((sq_lt_sq₀ hu.le hs.le).mpr hu')
  have hr₂ := sub_pos.mpr hr'
  obtain ⟨η,hη,close⟩ := Metric.continuousAt_iff.mp
    ((contact_arc_continuous c s).continuousAt (x := u^2)) (ρ/2) (by positivity)
  obtain ⟨τ,ht,ht',tv,tz,tx⟩ :=
    contact_parameters a b hk hr hr' hρ (lt_min hρ hη)
  obtain ⟨χ,hχ,shift⟩ := contact_shift hc hs unit ht
  refine ⟨χ,hχ,?_⟩
  filter_upwards [eventually_gt_atTop 0,contact_loss_limit.eventually_lt_const ht,
      contact_loss_limit.eventually_lt_const (by positivity : 0 < (1/2-r)^2/8),
      contact_loss_limit.eventually_lt_const
        (by positivity : 0 < contactFloor a b r * spinSlope r * (s^2-u^2)^2)]
    with n hn hd small narrow
  intro k i j hi hj z x y away
  obtain ⟨_,_,lo,bound⟩ := retained_contact hp hp' hq hq' unit h hn k i j hi hj small.le
  have hi' := retained_range hp hp' hq hq' hc hs unit h hn k i j hi hj small.le narrow
  apply shift x y (level_fraction k i).1.1 hi'.le (level_fraction k j).1.1
  by_contra! edge
  have d : (z-r)^2/4 + contactFloor a b r*spinSlope r*(x-u^2)^2 < τ + τ/(a+b) :=
    (bound τ ht.le edge).trans_lt (add_lt_add_left hd _)
  have zsmall : |z-r| < ρ := abs_lt_of_sq_lt_sq (by
    linarith only [d,tz,mul_nonneg (mul_pos hk sr).le (sq_nonneg (x-u^2))]) hρ.le
  have xsmall : |x-u^2| < min ρ η := by
    apply abs_lt_of_sq_lt_sq _ (lt_min hρ hη).le
    apply (mul_lt_mul_iff_right₀ (mul_pos hk sr)).mp
    linarith only [d,tx,sq_nonneg (z-r)]
  have closex := close (x := x) (by rw [Real.dist_eq]; exact (lt_min_iff.mp xsmall).2)
  rw [Real.dist_eq,contact_center hu hv uv] at closex
  have vlim : (a+b)*contactLoss n/contactFloor a b r < ρ/2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd.le (add_pos ha hb).le) hk.le).trans_lt tv
  change y - (a+b)*contactLoss n/contactFloor a b r ≤ contactArc c s x at lo
  have ysmall : |y-(s*v-c*u)^2| < ρ := by
    rw [abs_lt] at closex ⊢
    constructor <;> linarith only [closex.1,closex.2,vlim,lo,edge,ht']
  rcases away with bad|bad|bad
  · exact zsmall.not_ge bad
  · exact (lt_min_iff.mp xsmall).1.not_ge bad
  · exact ysmall.not_ge bad

end SpinLattice

#print axioms SpinLattice.contact_loss_limit
#print axioms SpinLattice.contact_arc_continuous
#print axioms SpinLattice.contact_center
#print axioms SpinLattice.contact_shift
#print axioms SpinLattice.contact_parameters
#print axioms SpinLattice.retained_separation
