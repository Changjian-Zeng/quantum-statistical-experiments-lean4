import EndTerms
noncomputable section
namespace SpectralPairs
open Filter Topology
variable {a b c : ℂ} {t r : ℝ}

set_option maxHeartbeats 600000 in
theorem outer_limit (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    (e : ZeroLine a b c t r (t*r)) :
    lastForm a b c * (a*(a+b-1)-lastForm a b c) = 0 := by
  let W (s : ℂ × ℂ) := tip (firstForm a b c s.1 s.2)
    (nextForm a b c s.1 s.2) (lastForm a b c) s.1 s.2 (s.1*s.2)
  have cont : Continuous W := by
    have ht : Continuous (fun s : ℂ × ℂ => s.1) := continuous_fst
    have hr : Continuous (fun s : ℂ × ℂ => s.2) := continuous_snd
    have hT := ((continuous_const (y := a)).add (ht.const_mul b)).add ((ht.const_mul c).mul hr)
    have hS := ((continuous_const (y := a+b-1)).add (hr.const_mul (a+c-1))).add
      ((ht.const_mul (b+c-1)).mul hr)
    have hG : Continuous (fun _ : ℂ × ℂ => lastForm a b c) := continuous_const
    have hh := ((ht.mul hr).const_add 1).pow 2
    have v := (ht.mul hr).mul (((hT.mul hS).sub ((ht.mul hr).mul hG)).pow 2)
    have y := ((((ht.mul hr).mul hT).mul hS).mul hG)
    have z := ((y.sub ((hr.mul (hT.pow 3)).mul hG)).sub (ht.mul (hS.pow 3))).sub
      ((((ht.pow 2).const_mul 3).mul (hr.pow 2)).mul (hG.pow 2))
    have l := ((hT.mul hS).mul hG).add (((ht.const_mul 3).mul hr).mul (hG.pow 2))
    exact ((v.add (hh.mul z)).add ((hh.pow 2).mul l)).sub ((hh.pow 3).mul (hG.pow 2))
  have L := (cont.tendsto _).comp ((limit_power ht lt).prodMk_nhds (limit_power hr lr))
  have z : W (0,0) = 0 := by
    apply tendsto_nhds_unique L
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    have h := e i
    rw [Complex.ofReal_mul,mul_pow,line_outer] at h
    have nz {v : ℝ} (p : 0 < v) := pow_ne_zero i (Complex.ofReal_ne_zero.mpr p.ne')
    exact ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ (nz ht))
      (pow_ne_zero _ (nz hr)))).symm
  simp only [W, tip, firstForm, nextForm] at z
  linear_combination z

theorem powers_id (ht : 0 < t) :
    Tendsto (fun i : ℕ => (t:ℂ)^i / (t:ℂ)^i) atTop (𝓝 1) := by
  simpa only [div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))]
    using (show Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) from tendsto_const_nhds)

theorem powers_lt (ht : 0 < t) (hr : 0 < r) (e : t < r) :
    Tendsto (fun i : ℕ => (t:ℂ)^i / (r:ℂ)^i) atTop (𝓝 0) := by
  simpa [Complex.ofReal_div, div_pow] using limit_power (div_pos ht hr) ((div_lt_one hr).mpr e)

structure Admissible (a b c : ℂ) : Prop where
  ha : 0 < a.re
  hb : 0 < b.re
  hc : 0 < c.re
  hd : 0 < (a+b-1).re
  hf : 0 < (b+c-1).re
  hg : 0 < (lastForm a b c).re
  realA : a.im = 0
  realB : b.im = 0
  realC : c.im = 0
  ab : a = 1 → b = 1 → False
  bc : b = 1 → c = 1 → False
  ac : a = 1 → c = 1 → False

theorem Admissible.reverse (p : Admissible a b c) : Admissible c b a := by
  refine ⟨p.hc,p.hb,p.ha,?_,?_,?_,p.realC,p.realB,p.realA,
    fun h k => p.bc k h,fun h k => p.ab k h,fun h k => p.ac k h⟩
  · rw [add_comm c]; exact p.hf
  · rw [add_comm b]; exact p.hd
  · rw [show lastForm c b a = lastForm a b c by unfold lastForm;ring]
    exact p.hg

theorem pos_nz {z : ℂ} (p : 0 < z.re) : z ≠ 0 := fun h => by simp [h] at p

theorem first_end (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    (ne : t ≠ r) (p : Admissible a b c) (e : ZeroLine a b c t r t) : a^2 = a+b-1 := by
  rcases lt_or_gt_of_ne ne with l|l
  · have g := leading ht lt hr lr (fun i => pow_ne_zero i (Complex.ofReal_ne_zero.mpr hr.ne'))
      (powers_lt ht hr l) (powers_id hr) e
    rw [zero_mul,one_mul,zero_sub] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right
      (neg_ne_zero.mpr (mul_ne_zero (pos_nz p.ha) (pos_nz p.hg))))
  · have g := leading ht lt hr lr (fun i => pow_ne_zero i (Complex.ofReal_ne_zero.mpr ht.ne'))
      (powers_id ht) (powers_lt hr ht l) e
    rw [zero_mul,zero_mul,one_mul,sub_zero] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (pow_ne_zero _ (pos_nz p.hd)))

theorem last_end (ht : 0 < t) (lt : t < 1) (hr : 0 < r) (lr : r < 1)
    (ne : t ≠ r) (p : Admissible a b c) (e : ZeroLine a b c t r r) :
    (a+b-1)^2 = a*lastForm a b c := by
  rcases lt_or_gt_of_ne ne with l|l
  · have g := trailing ht lt hr lr (fun i => pow_ne_zero i (Complex.ofReal_ne_zero.mpr hr.ne'))
      (powers_lt ht hr l) (powers_id hr) e
    rw [zero_mul,one_mul,sub_zero] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (pow_ne_zero _ (pos_nz p.ha)))
  · have g := trailing ht lt hr lr (fun i => pow_ne_zero i (Complex.ofReal_ne_zero.mpr ht.ne'))
      (powers_id ht) (powers_lt hr ht l) e
    rw [zero_mul,one_mul,zero_sub] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (neg_ne_zero.mpr (pos_nz p.hd)))

end SpectralPairs
