import LatticeReturn.FarBounds
import LatticeReturn.FarSelection
import LatticeReturn.FarLimits

noncomputable section
namespace LatticeReturn
open Real Filter Topology

namespace Far
variable {N M : ℕ → ℕ} {a b : ℕ → ℤ} {θ z : ℝ}

theorem scaled_bound (hm : Tendsto (fun n => (M n : ℝ)/(N n : ℝ)) atTop (𝓝 1))
    (ha : Tendsto (fun n => (a n : ℝ)/(N n : ℝ)) atTop (𝓝 θ)) (q t : ℝ) :
    Tendsto (fun n => ((M n : ℝ)*q - t*a n)/(N n : ℝ)) atTop (𝓝 (q - t*θ)) := by
  have h := (hm.mul_const q).sub (ha.const_mul t)
  rw [one_mul] at h
  exact h.congr (fun _ => by ring)

theorem scaled_low (hm : Tendsto (fun n => (M n : ℝ)/(N n : ℝ)) atTop (𝓝 1))
    (ha : Tendsto (fun n => (a n : ℝ)/(N n : ℝ)) atTop (𝓝 θ))
    (hb : Tendsto (fun n => (b n : ℝ)/(N n : ℝ)) atTop (𝓝 z)) (q t : ℝ) :
    Tendsto (fun n => ((M n : ℝ)*q - t*b n - |(b n:ℝ) - a n|/2)/(N n : ℝ))
      atTop (𝓝 (q - t*z - |z-θ|/2)) := by
  refine ((scaled_bound hm hb q t).sub ((hb.sub ha).abs.div_const 2)).congr (fun n => ?_)
  rw [← sub_div (b n:ℝ) (a n:ℝ),abs_div,abs_of_nonneg (Nat.cast_nonneg (N n) : (0:ℝ) ≤ N n)]
  ring

theorem scaled_high (hn : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => (a n : ℝ)/(N n : ℝ)) atTop (𝓝 θ))
    (hb : Tendsto (fun n => (b n : ℝ)/(N n : ℝ)) atTop (𝓝 z)) (q t : ℝ) :
    Tendsto (fun n => ((N n : ℝ)*q - t*b n + ((b n:ℝ) - a n)/2)/(N n : ℝ))
      atTop (𝓝 (q - t*z + (z-θ)/2)) := by
  exact ((scaled_bound (ratio_self hn) hb q t).add ((hb.sub ha).div_const 2)).congr
    (fun _ => by ring)

variable {C D : Step} {J : ℝ}

theorem low (h : Contact C D J) (ld : D.LocalLimit) (d : ℕ)
    (hn : Tendsto N atTop atTop) (ha : Tendsto (fun n => (a n : ℝ) / (N n : ℝ)) atTop (𝓝 θ))
    (hp : 0 < θ) (hc : θ < C.mu (1/2)) :
    ∀ᶠ n in atTop, C.W (N n) (a n) ≤ exp ((d:ℝ)*J) * D.W (N n-d) (a n) := by
  obtain ⟨t,ht,ht',s,gap⟩ := far_low_selection (C.G_deriv _) D.mu_cont D.mu_zero
    (h.left.trans h.right.symm) h.below hp hc
  let M := fun n => N n - d
  have hm : Tendsto M atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have hr : Tendsto (fun n => (M n : ℝ)/(N n : ℝ)) atTop (𝓝 1) := ratio_diff hn d
  have hb := center_ratio hn hr (D.mu s)
  have comp := far_compare (u := 1) hn hm (fun n => Nat.sub_le (N n) d) D ld s
    (scaled_bound (ratio_self hn) ha (C.G t) t) (scaled_low hr ha hb (D.G s) s)
    gap (exp_pos ((d:ℝ)*J))
  filter_upwards [comp] with n he
  rw [one_mul,mul_assoc] at he
  exact (W_upper C (N n) (a n) ht ht').trans
    (he.trans (mul_le_mul_of_nonneg_left (W_lower D (M n) (a n) s _) (exp_pos _).le))

theorem residual_bridge (h : Contact C D J) {n d : ℕ} (hn : d ≤ n) (j : ℤ)
    (le : exp ((d:ℝ)*J) * residual D (n-d) j ≤ residual C n j) :
    C.W n j ≤ exp ((d:ℝ)*J) * D.W (n-d) j := by
  have e : residual C n j + C.W n j =
      exp ((d:ℝ)*J) * (residual D (n-d) j + D.W (n-d) j) := by
    rw [residual_add,residual_add,h.left,h.right,← exp_add,Nat.cast_sub hn]
    congr 1
    ring
  rw [mul_add] at e
  linarith

theorem high (h : Contact C D J) (lc : C.LocalLimit) (d : ℕ)
    (hn : Tendsto N atTop atTop) (ha : Tendsto (fun n => (a n : ℝ) / (N n : ℝ)) atTop (𝓝 θ))
    (hd : D.mu (1/2) < θ) (hu : θ ≤ 1) :
    ∀ᶠ n in atTop, C.W (N n) (a n) ≤ exp ((d:ℝ)*J) * D.W (N n-d) (a n) := by
  obtain ⟨t,ht,s,hs,gap⟩ := far_high_selection (D.G_deriv _) C.G_cont C.mu_cont C.mu_strict
    (C.mu_high h.large) (h.left.trans h.right.symm) h.above hd hu
  have hb := center_ratio hn (ratio_self hn) (C.mu s)
  have gap' : D.G t - t*θ < C.G s - s*C.mu s + (C.mu s - θ)/2 := by linarith
  have p : 0 < 1-exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have comp := far_compare (u := exp ((d:ℝ)*J)) hn hn (fun _ => le_rfl) C lc s
    (scaled_bound (ratio_diff hn d) ha (D.G t) t) (scaled_high hn ha hb (C.G s) s)
    gap' p
  filter_upwards [comp,hn.eventually (eventually_ge_atTop d),(hb.sub ha).eventually
    (lt_mem_nhds (sub_pos.mpr hs)),(real_top hn).eventually (eventually_gt_atTop 0)] with n he hnd hlt pos
  have gt : a n < center N (C.mu s) n := by
    exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp (sub_pos.mp hlt)
  apply residual_bridge h hnd
  exact (mul_le_mul_of_nonneg_left (residual_upper _ _ _ ht) (exp_pos _).le).trans
    (he.trans (residual_lower C (N n) (a n) s (show a n + 1 ≤ center N (C.mu s) n from gt)))

end Far

theorem far {C D : Step} {J : ℝ} (h : Contact C D J) (lc : C.LocalLimit)
    (ld : D.LocalLimit) (d : ℕ) (N : ℕ → ℕ) (a : ℕ → ℤ) (θ : ℝ)
    (hn : Tendsto N atTop atTop) (ha : Tendsto (fun n => (a n : ℝ) / (N n : ℝ)) atTop (𝓝 θ))
    (hp : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ n in atTop, C.W (N n) (a n) ≤ exp ((d:ℝ)*J) * D.W (N n-d) (a n) := by
  rcases lt_or_ge θ (C.mu (1/2)) with lo|hi
  · exact Far.low h ld d hn ha hp lo
  exact Far.high h lc d hn ha (h.slope.trans_le hi) hu

end LatticeReturn
