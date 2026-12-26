import AngleSmooth
import AngleTail
import AngleTurning
noncomputable section
namespace AngleMerge
open Real AngleCircle AngleArc AngleContact AngleSaddle AngleScale AngleTurning
open scoped ContDiff
set_option maxHeartbeats 1000000

variable {c s r θ d m b a y ρ C L : ℝ} {N i j : ℕ}

def constant (m θ : ℝ) := ((m * loss θ)^3)⁻¹

def point (c s r : ℝ) (N i j : ℕ) : AngleSmooth.Point := ((c,s,r),(N,i,j))

def good (c s r θ d m b : ℝ) (N i j : ℕ) : Prop :=
  0 < entry c s N i j ∧ 0 < AngleSmooth.value θ (point c s r N i j) ∧
  ContDiffAt ℝ ∞ (fun p => log (AngleSmooth.value θ p)) (point c s r N i j) ∧
  |log (entry c s N i j) - log (AngleSmooth.value θ (point c s r N i j))| ≤
    (1/(8*d^3)+2*AngleTail.scale (constant m θ) b)/(N:ℝ)^3

theorem common (h : Interior c s r) (ha : 0 < θ) (hs : θ < π/2)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 < L) (hn : L^3 = N)
    (li : d*N ≤ (i:ℝ)) (hi : d*N ≤ (N:ℝ)-i)
    (lj : d*N ≤ (j:ℝ)) (hj : d*N ≤ (N:ℝ)-j)
    (hm : 0 < m) (hc : m * L^2 ≤ curve c s r N j)
    (big : 2*AngleTail.scale (constant m θ) b ≤ (N:ℝ)^3)
    (mid : center c s r N j ≤ b * N * arc c s r N i j θ) :
    good c s r θ d m b N i j := by
  have hn' : 0 < (N:ℝ) := hn ▸ pow_pos hl _
  have w := mul_pos hd hn'
  have hj' := sub_pos.mp (w.trans_le hj)
  have jn : j ≤ N := by exact_mod_cast hj'.le
  have p : θ ≤ π := by linarith [pi_pos]
  have z : 0 < loss θ := lt_of_lt_of_le (by positivity) (loss_lower ha.le p)
  have cm : 0 < constant m θ := by unfold constant; positivity
  have cv : 0 ≤ curve c s r N j := le_trans (by positivity) hc
  have ix : (N:ℝ)^2 ≤ constant m θ * (curve c s r N j * loss θ)^3 := by
    rw [constant, inv_mul_eq_div, le_div_iff₀ (by positivity), ← hn]
    calc
      _ = (m * L^2 * loss θ)^3 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨pos,model,err⟩ := AngleTail.cubic h.radius h.plus h.minus ha.le p cv hd hn'
    li hi lj hj cm hb big ix mid
  have mt : AngleSmooth.value θ (point c s r N i j) = AngleModel.model c s r N i j θ :=
    AngleLocal.model_integer h.left h.right h.radius h.inside ha.le hs i jn
  have g : 0 < AngleSmooth.value θ (point c s r N i j) := mt.symm ▸ model
  have hp : point c s r N i j ∈ AngleSmooth.interiorSet :=
    ⟨⟨h.left,h.right,h.radius,h.inside⟩,w.trans_le li,sub_pos.mp (w.trans_le hi),w.trans_le lj,hj'⟩
  exact ⟨pos,g,AngleSmooth.log_model_at ha.le hs hp g,by rw [mt]; exact err⟩

theorem saddle (h : Interior c s r) (ha : 0 < θ) (hs : θ < π/2)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 < L) (hn : L^3 = N)
    (li : d*N ≤ (i:ℝ)) (hi : d*N ≤ (N:ℝ)-i)
    (lj : d*N ≤ (j:ℝ)) (hj : d*N ≤ (N:ℝ)-j)
    (hyj : (j:ℝ) = N*y) (hp : 0 < a) (gap : (a/L)^2 ≤ Y c s r-y)
    (upper : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2))
    (big : 2*AngleTail.scale (constant (a*√(q c s r*B c s r)) θ) b ≤ (N:ℝ)^3)
    (mid : center c s (r*scale c s r y) N j ≤ b*N*arc c s (r*scale c s r y) N i j θ) :
    good c s (r*scale c s r y) θ d (a*√(q c s r*B c s r)) b N i j := by
  have hy := sub_pos.mp ((pow_pos (div_pos hp hl) 2).trans_le gap)
  have nn : 0 < (N:ℝ) := hn ▸ pow_pos hl _
  have jn : j ≤ N := by exact_mod_cast (sub_pos.mp ((mul_pos hd nn).trans_le hj)).le
  exact common (inside h (scale_pos _ _ _ _) (scale_lt_one h hy)) ha hs hd hb hl hn
    li hi lj hj (mul_pos hp (sqrt_pos.mpr (mul_pos (q_pos h) (B_pos h))))
    (saddle_curve_scale h jn hyj hl hn hp gap upper) big mid

theorem turning (h : Interior c s r) (ha : 0 < θ) (hs : θ < π/2)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 < L) (hn : L^3 = N)
    (li : d*N ≤ (i:ℝ)) (hi : d*N ≤ (N:ℝ)-i)
    (lj : d*N ≤ (j:ℝ)) (hj : d*N ≤ (N:ℝ)-j)
    (hyj : (j:ℝ) = N*y) (hp : 0 < ρ) (ht : 2*ρ ≤ L)
    (hc : 0 ≤ C) (hy : -C*(ρ/L)^2 ≤ Y c s r-y)
    (he : err c s r C*ρ ≤ q c s r*L)
    (big : 2*AngleTail.scale (constant (q c s r*ρ) θ) b ≤ (N:ℝ)^3)
    (mid : center c s (r*exp (-(ρ/L))) N j ≤ b*N*arc c s (r*exp (-(ρ/L))) N i j θ) :
    good c s (r*exp (-(ρ/L))) θ d (q c s r*ρ) b N i j := by
  have nn : 0 < (N:ℝ) := hn ▸ pow_pos hl _
  have jn : j ≤ N := by exact_mod_cast (sub_pos.mp ((mul_pos hd nn).trans_le hj)).le
  exact common (inside h (exp_pos _) (shift_lt (div_pos hp hl))) ha hs hd hb hl hn
    li hi lj hj (mul_pos (q_pos h) hp)
    (turning_curve_scale h jn hyj hl hn hp ht hc hy he) big mid

end AngleMerge

