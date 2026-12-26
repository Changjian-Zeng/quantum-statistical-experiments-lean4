import ArcUniform

noncomputable section
namespace ArcDifferential
open Real Filter Topology Set MeasureTheory AngleContact AngleMoment AngleCubic
set_option maxHeartbeats 2000000

def envelope (K B : ℝ) (d : ℕ) (v : ℝ) :=
  (K * exp (B + (B*π)^2/4)) * ((1+|v|)^d * exp (-(1/π^2)*v^2))

theorem integrable_envelope (K B : ℝ) (d : ℕ) : Integrable (envelope K B d) := by
  have g (j : ℕ) : Integrable (fun v : ℝ => |v|^j * exp (-(1/π^2)*v^2)) := by
    have h : (-1:ℝ) < j := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg j)
    have f := (integrable_rpow_mul_exp_neg_mul_sq (show 0 < 1/π^2 by positivity) h).norm
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)] using f
  have f (n : ℕ) : Integrable (fun v : ℝ => (|v|^(d-n) * (d.choose n:ℝ)) *
      exp (-(1/π^2)*v^2)) := by
    apply ((g (d-n)).mul_const (d.choose n:ℝ)).congr
    exact Eventually.of_forall fun v => mul_right_comm _ _ _
  have h := integrable_finsetSum (Finset.range (d+1))
    (f := fun n v => (|v|^(d-n) * (d.choose n:ℝ)) * exp (-(1/π^2)*v^2))
    (fun n _ => f n)
  apply (h.const_mul (K * exp (B+(B*π)^2/4))).congr
  exact Eventually.of_forall fun v => by simp [envelope,add_pow,Finset.sum_mul]

theorem exp_bound (v B : ℝ) :
    exp (B*(1+|v|)) * AngleVertical.majorant v ≤
      exp (B+(B*π)^2/4) * exp (-(1/π^2)*v^2) := by
  rw [AngleVertical.majorant,← exp_add,← exp_add,exp_le_exp]
  have a := sq_nonneg (B*π^2-2*|v|)
  field_simp
  nlinarith [sq_abs v]

def Node.offsetWeight (p : Node) (m : List Coord) (x : Coord) (v : ℝ) :=
  p.multiplier m v * Complex.exp (p.weight x v)

def Node.tilt (p : Node) (θ : ℝ) (m : List Coord) (x : Coord) (v : ℝ) :=
  clipped p.c p.s p.radius p.H (X p.r) p.y p.t θ (p.offsetWeight m x) v

theorem Node.tilt_measurable (p : Node) (θ : ℝ) (m : List Coord) (x : Coord) :
    Measurable (p.tilt θ m x) :=
  clipped_measurable ((p.measurable m).mul
    (Complex.continuous_exp.measurable.comp (AngleScore.score_measurable _ _ _ _ _ _ _)))

theorem Node.tilt_integral (p : Node) {θ : ℝ} (ht : 0 < p.t) (ha : 0 < θ)
    (m : List Coord) (x : Coord) :
    (2*π)⁻¹ * (∫ v : ℝ, p.tilt θ m x v) = field p.base p.line p.t θ m x := by
  unfold Node.tilt
  rw [change_variable ht ha.le]
  unfold AngleMoment.integral weighted offsetWeight multiplier field base line
  simp_rw [Complex.exp_add,mul_assoc, mul_comm (Complex.exp (p.weight x _))]

theorem Node.tilt_bound {p : Node} {θ K B : ℝ} {m : List Coord} {x : Coord}
    (e : Active p θ) (hy : p.y ∈ Icc (0:ℝ) 1) (hK : 0 < K)
    (ht : 1 ≤ p.H*d₂ p.c p.s p.y p.radius*p.t^2)
    (hk : ∀ v : ℝ, |p.t*v| ≤ θ → ‖p.multiplier m v‖ ≤ K*(1+|v|)^m.length)
    (hb : ∀ v : ℝ, |p.t*v| ≤ θ → ‖p.weight x v‖ ≤ B*(1+|v|)) (v : ℝ) :
    ‖p.tilt θ m x v‖ ≤ envelope K B m.length v := by
  unfold tilt
  by_cases h : p.t*v ∈ Ioc (-θ) θ
  · have hv := abs_le.mpr ⟨h.1.le,h.2⟩
    have b := norm_scaled (AngleBridge.inside e.inside e.scale) e.size hy.1 hy.2 ht
      (hv.trans_lt e.high) (X p.r)
    rw [clipped_eq e.scale h, Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [offsetWeight,mul_assoc,norm_mul,norm_mul,Complex.norm_exp]
    have hw := exp_le_exp.mpr ((Complex.re_le_norm _).trans (hb v hv))
    have a := (mul_le_mul hw b (norm_nonneg _) (exp_pos _).le).trans (exp_bound v B)
    apply (mul_le_mul (hk v hv) a (by positivity) (by positivity)).trans_eq
    unfold envelope
    ring
  rw [clipped,indicator_of_notMem h,norm_zero,envelope]
  positivity

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {P : ι → Node} {C S R a θ : ℝ} {x : ι → Coord}

theorem Regime.offset_limit (g : Regime l P C S R a θ) (hx : Tendsto x l (𝓝 0))
    (m : List (Path l)) :
    Tendsto (fun n => field (P n).base (P n).line (P n).t θ
      (m.map (fun d => d.vec n)) (x n)) l
      (𝓝 ((m.map (fun d => d.limit C S R)).prod *
        (exp (a-1/3) * iteratedDeriv m.length AiryEquation.value a))) := by
  obtain ⟨_,o,b,f,z⟩ := AngleShift.limits g.base (Eventually.of_forall g.inside)
    g.hc g.hs g.hr g.ht (Eventually.of_forall g.pos) (Eventually.of_forall g.eq) g.arg
  have hw : Tendsto (fun n => (P n).radius) l (𝓝 R) := by
    have hy := g.hr.mul ((Real.continuous_exp.tendsto _).comp g.ht.neg)
    rw [neg_zero,exp_zero,mul_one] at hy
    exact hy
  obtain ⟨L,u,v⟩ := AngleTransition.bounded g.base g.hc g.hs hw
  obtain ⟨K,hK,hk⟩ := g.mixed_bound (fun d : Path l => d.tends) m
  obtain ⟨B,_,hb⟩ := g.weight_bound hx
  let W := fun n => m.map (fun d => d.vec n)
  let T := fun n => (P n).tilt θ (W n) (x n)
  let A := (m.map (fun d => d.limit C S R)).prod
  let Q := fun v : ℝ => ((A:ℂ)*(-1+(v:ℂ)*Complex.I)^m.length * Complex.exp (target a v)).re
  have h (v₀ : ℝ) : Tendsto (fun n => T n v₀) l (𝓝 (Q v₀)) := by
    have m₀ := g.ht.mul_const v₀
    rw [zero_mul] at m₀
    have r := exp_limit (fun n => AngleBridge.inside (g.inside n) (g.pos n))
      (fun n => (g.active n).size) (fun n => (g.range n).1) (fun n => (g.range n).2)
      u v g.ht z o b f v₀
    have y := Complex.continuous_exp.continuousAt.tendsto.comp (g.weight_limit hx v₀)
    simp only [slope,AngleDirectional.coefficient,Prod.fst_zero,Prod.snd_zero,sub_zero,
      zero_mul,Complex.ofReal_zero,Complex.exp_zero] at y
    have c := (g.mixed_limit (fun d : Path l => d.tends) m v₀).mul y
    rw [mul_one] at c
    apply (Complex.continuous_re.continuousAt.tendsto.comp (c.mul r)).congr'
    filter_upwards [m₀.eventually_const_lt (neg_neg_of_pos g.arc),
      m₀.eventually_lt_const g.arc] with n hn hm
    exact (clipped_eq (A := (P n).offsetWeight (W n) (x n)) (c := (P n).c) (s := (P n).s)
      (R := (P n).radius) (H := (P n).H) (x := X (P n).r) (y := (P n).y) (g.pos n) (show (P n).t*v₀ ∈ Ioc (-θ) θ from ⟨hn,hm.le⟩)).symm
  have k : Tendsto (fun n => ∫ v, T n v) l (𝓝 (∫ v, Q v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := T)
      (envelope K B m.length) ?_ ?_ (integrable_envelope K B m.length) ?_
    · exact Eventually.of_forall fun n =>
        ((P n).tilt_measurable θ (W n) (x n)).aestronglyMeasurable
    · filter_upwards [b.eventually_const_lt (show (1:ℝ)<2 by norm_num),hk,hb] with n hn h₁ h₂
      have k := Node.tilt_bound (m := W n) (g.active n) (g.range n) hK hn.le
        (by simpa only [W,List.length_map] using h₁) h₂
      have q : (W n).length = m.length := List.length_map _
      rw [q] at k
      exact Eventually.of_forall k
    · exact Eventually.of_forall h
  rw [← vertical]
  apply (k.const_mul ((2*π)⁻¹)).congr'
  exact Eventually.of_forall fun n => (P n).tilt_integral (g.pos n) g.arc _ _

end ArcDifferential

