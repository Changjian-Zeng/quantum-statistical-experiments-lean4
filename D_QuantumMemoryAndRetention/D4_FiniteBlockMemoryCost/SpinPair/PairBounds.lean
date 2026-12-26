import PairExpansion

noncomputable section
namespace SpinPair
open Real Finset
set_option maxHeartbeats 1600000

variable {u v c s H W i t B : ℝ}

theorem arm_error (hu : 0 < u) (hv : 0 < v) (h : u^2+v^2=1)
    (hH : 0 < H) (hw : 1 ≤ W) (hi : 0 ≤ i) (hi' : i ≤ H) (he : |i-H*u^2| ≤ 2*W) :
    |arm H i-H*(u*v)| ≤ 3*W/(u*v) := by
  have h₁ : 0 ≤ H*u^2 := by positivity
  have h₂ : H*u^2 ≤ H := mul_le_of_le_one_right hH.le (by linarith [sq_nonneg v])
  have h₃ : |H-i-H*u^2| ≤ H := abs_le.mpr (by constructor <;> linarith)
  have h₄ : |H-i| ≤ H := by rw [abs_of_nonneg (by linarith : 0 ≤ H-i)]; linarith
  have e : (arm H i)^2 = (i+1)*(H-i) := sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have eq : (arm H i-H*(u*v))*(arm H i+H*(u*v)) =
      (i-H*u^2)*(H-i-H*u^2)+(H-i) := by
    linear_combination e - H^2*u^2*h
  have g := abs_add_le ((i-H*u^2)*(H-i-H*u^2)) (H-i)
  rw [← eq,abs_mul,abs_mul,abs_of_nonneg
    (show 0 ≤ arm H i + H*(u*v) by unfold arm; positivity)] at g
  have z := g.trans (add_le_add (mul_le_mul he h₃ (abs_nonneg _) (by linarith)) h₄)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hH
  linarith only [z,mul_le_mul_of_nonneg_left hw hH.le,
    mul_nonneg (abs_nonneg (arm H i-H*(u*v))) (show 0 ≤ arm H i by unfold arm; positivity)]

theorem envelope_bound (hw : 1 ≤ W) (lo : -1 ≤ t) (hi : t ≤ W+1) :
    |envelope W t| ≤ 81*W^4 := by
  unfold envelope
  have a : |t| ≤ 3*W := abs_le.mpr (by constructor <;> linarith)
  have b : |t+1| ≤ 3*W := abs_le.mpr (by constructor <;> linarith)
  have c : |W-t| ≤ 3*W := abs_le.mpr (by constructor <;> linarith)
  have d : |W+1-t| ≤ 3*W := abs_le.mpr (by constructor <;> linarith)
  simp only [abs_mul]
  apply le_trans (b := 3*W*(3*W)*(3*W)*(3*W))
  · gcongr
  · exact le_of_eq (by ring)

theorem second_bound (hw : 1 ≤ W) (lo : 0 ≤ t) (hi : t ≤ W) :
    |envelope W (t-1) + envelope W (t+1) - 2*envelope W t| ≤ 30*W^2 := by
  rw [show envelope W (t-1) + envelope W (t+1) - 2*envelope W t =
      12*t^2-12*W*t+2*W^2-2*W by unfold envelope; ring]
  rw [abs_le]
  constructor <;> nlinarith

def response (u v : ℝ) := 192+486/(u*v)

theorem packet_bound (hc : 0 < c) (hs : 0 < s) (un : c^2+s^2=1)
    (hu : 0 < u) (hv : 0 < v) (h : u^2+v^2=1) (hH : 0 < H)
    (hw : 1 ≤ W) (h₀ : H ≤ W^3) (b₁ : 1 ≤ B) (b₂ : B+W ≤ H)
    (lo : H*u^2 ≤ B) (hi : B ≤ H*u^2+1) (ht : 0 ≤ t) (ht' : t ≤ W) :
    |residual c s H B W ((s*v-c*u)^2) t| ≤ response u v * W^5 := by
  have wp : 0 < W := by linarith
  have q : u*v ≤ 1 := by nlinarith [sq_nonneg (u-v)]
  have g : |s*c| ≤ 1 := by rw [abs_of_pos (mul_pos hs hc)]; nlinarith [sq_nonneg (s-c)]
  have da : |s^2-c^2| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  have e := arm_error hu hv h hH hw (i:=B+t-1) (by linarith) (by linarith)
    (abs_le.mpr (by constructor <;> linarith))
  have f := arm_error hu hv h hH hw (i:=B+t) (by linarith) (by linarith)
    (abs_le.mpr (by constructor <;> linarith))
  have diag : |(s^2-c^2)*(B+t-H*u^2)*envelope W t| ≤ 162*W^5 := by
    have a : |B+t-H*u^2| ≤ 2*W := abs_le.mpr (by constructor <;> linarith)
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul da a (abs_nonneg _) zero_le_one)
      (envelope_bound hw (by linarith) (by linarith)) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have dif : |H*(u*v)*(envelope W (t-1) + envelope W (t+1) - 2*envelope W t)| ≤ 30*W^5 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < H*(u*v))]
    exact (mul_le_mul ((mul_le_of_le_one_right hH.le q).trans h₀)
      (second_bound hw ht ht') (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have mulr {x y : ℝ} (a : |x| ≤ 3*W/(u*v)) (b : |y| ≤ 81*W^4) :
      |x*y| ≤ 243/(u*v)*W^5 := by
    rw [abs_mul]
    exact (mul_le_mul a b (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have d1 := mulr e (envelope_bound hw (t:=t-1) (by linarith) (by linarith))
  have d2 := mulr f (envelope_bound hw (t:=t+1) (by linarith) (by linarith))
  have id : residual c s H B W ((s*v-c*u)^2) t =
      -((s^2-c^2)*(B+t-H*u^2)*envelope W t) -
        s*c*((arm H (B+t-1)-H*(u*v))*envelope W (t-1) +
          (arm H (B+t)-H*(u*v))*envelope W (t+1) +
          H*(u*v)*(envelope W (t-1) + envelope W (t+1) - 2*envelope W t)) := by
    unfold residual
    linear_combination -H*s^2*envelope W t*h
  rw [id]
  apply le_trans (abs_sub _ _)
  rw [abs_neg,abs_mul (s*c)]
  refine (add_le_add diag ((mul_le_of_le_one_left (abs_nonneg _) g).trans
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add d1 d2)) dif)))).trans_eq ?_
  unfold response
  ring

end SpinPair
