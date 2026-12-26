import SpinScaling

noncomputable section
namespace SpinLattice
open Real
set_option maxHeartbeats 1500000

def logCount (h i : ℕ) := log (i.factorial:ℝ) - i*log (h:ℝ)
def entropyPart (h i : ℕ) := (i:ℝ)*(log ((i:ℝ)/h)-1)

theorem log_factor (i : ℕ) :
    i*log (i:ℝ) - i ≤ log (i.factorial:ℝ) ∧
    log (i.factorial:ℝ) ≤ i*log (i:ℝ) - i + 1 + log (i:ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases h : i = 0
    · subst i
      norm_num
    have hp : 0 < (i:ℝ) := by positivity
    have hq : 0 < (i:ℝ)+1 := by positivity
    have a := log_tangent hp hq
    have b := log_tangent hq hp
    rw [log_div hq.ne' hp.ne'] at a
    rw [log_div hp.ne' hq.ne'] at b
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul hq.ne'
      (by exact_mod_cast Nat.factorial_ne_zero i)]
    constructor <;> linarith only [a,b,ih.1,ih.2]

theorem count_error {n h i : ℕ} (hh : 0 < h) (hi : i ≤ h) (hn : h ≤ n) :
    |logCount h i - entropyPart h i| ≤ 1 + log (n:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases v : i = 0
  · subst i
    simpa [logCount,entropyPart] using add_nonneg zero_le_one (log_nonneg hn')
  have u := log_factor i
  have g := log_le_log (by positivity : 0 < (i:ℝ)) (Nat.cast_le.mpr (hi.trans hn))
  rw [logCount,entropyPart,log_div (by positivity) (by positivity),abs_le]
  constructor <;> linarith [log_nonneg hn']

theorem part_radius {n h i : ℕ} (hh : 0 < h) (hi : i ≤ h) (hn : h ≤ n) :
    |log ((i:ℝ)/h) - 1| ≤ 1 + log (n:ℝ) := by
  by_cases v : i = 0
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simpa [v] using le_add_of_nonneg_right (a:=(1:ℝ)) (log_nonneg hn')
  rw [log_div (by positivity) (by positivity),abs_le]
  have t : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr v
  have a := log_le_log (by positivity : 0 < (i:ℝ)) (Nat.cast_le.mpr hi)
  have b := log_le_log (by positivity : 0 < (h:ℝ)) (Nat.cast_le.mpr hn)
  constructor <;> linarith [log_nonneg t]

theorem part_comparison {n h k i j : ℕ} {a r : ℝ}
    (hh : 0 < h) (hi : i ≤ h) (hn : h ≤ n)
    (hk : 0 < k) (hj : j ≤ k) (hm : k ≤ n)
    (ha : 0 < a) (hr : 0 ≤ r)
    (bi : |(j:ℝ)-a*i| ≤ r) (bh : |(k:ℝ)-a*h| ≤ r) :
    |entropyPart k j - a*entropyPart h i| ≤ r*(1+log (n:ℝ)) + r := by
  have u := abs_le.mp bh
  have L := part_radius hh hi hn
  have R := part_radius hk hj hm
  have A := abs_le.mp (show |((j:ℝ)-a*i)*(log ((i:ℝ)/h)-1)| ≤ r*(1+log (n:ℝ)) by
    rw [abs_mul]; exact mul_le_mul bi L (abs_nonneg _) hr)
  have B := abs_le.mp (show |((j:ℝ)-a*i)*(log ((j:ℝ)/k)-1)| ≤ r*(1+log (n:ℝ)) by
    rw [abs_mul]; exact mul_le_mul bi R (abs_nonneg _) hr)
  unfold entropyPart
  rw [abs_le]
  by_cases zi : i = 0
  · simp only [zi,Nat.cast_zero,mul_zero,sub_zero,zero_mul] at B ⊢
    constructor <;> linarith
  by_cases zj : j = 0
  · simp only [zj,Nat.cast_zero,zero_mul] at A ⊢
    constructor <;> linarith
  have ih : 0 < (i:ℝ)/h := by positivity
  have jk : 0 < (j:ℝ)/k := by positivity
  have le₁ := log_tangent ih jk
  have le₂ := log_tangent jk ih
  rw [log_div jk.ne' ih.ne'] at le₁
  rw [log_div ih.ne' jk.ne'] at le₂
  have s := mul_le_mul_of_nonneg_left le₁ (Nat.cast_nonneg (α:=ℝ) k)
  have t := mul_le_mul_of_nonneg_left le₂ (show 0 ≤ a*h by positivity)
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at s
  rw [mul_assoc a,mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at t
  have x := mul_le_mul_of_nonneg_right u.2 ih.le
  have y := mul_le_mul_of_nonneg_right u.1 jk.le
  have z := mul_le_mul_of_nonneg_left ((div_le_one (by positivity : 0 < (h:ℝ))).mpr
    (Nat.cast_le.mpr hi)) hr
  have w := mul_le_mul_of_nonneg_left ((div_le_one (by positivity : 0 < (k:ℝ))).mpr
    (Nat.cast_le.mpr hj)) hr
  have fi : (h:ℝ)*(i/h:ℝ) = i := mul_div_cancel₀ _ (by positivity)
  have fj : (k:ℝ)*(j/k:ℝ) = j := mul_div_cancel₀ _ (by positivity)
  rw [mul_assoc a (h:ℝ) ((i:ℝ)/h),fi] at t
  have g : |log ((i:ℝ)/h)| ≤ 1 + log (n:ℝ) := by
    rw [abs_of_nonpos (log_nonpos ih.le ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hi)))]
    linarith [(abs_le.mp L).1]
  have u' : |log ((j:ℝ)/k)| ≤ 1 + log (n:ℝ) := by
    rw [abs_of_nonpos (log_nonpos jk.le ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hj)))]
    linarith [(abs_le.mp R).1]
  have l := abs_le.mp (show |((j:ℝ)-a*i)*log ((i:ℝ)/h)| ≤ r*(1+log (n:ℝ)) by
    rw [abs_mul]; exact mul_le_mul bi g (abs_nonneg _) hr)
  have u₀ := abs_le.mp (show |((j:ℝ)-a*i)*log ((j:ℝ)/k)| ≤ r*(1+log (n:ℝ)) by
    rw [abs_mul]; exact mul_le_mul bi u' (abs_nonneg _) hr)
  have g₁ : a*((h:ℝ)*(i/h:ℝ)) = a*i := by rw [fi]
  constructor
  · linarith only [l.1,s,x,z,g₁]
  · linarith only [u₀.2,t,y,w,fj]

end SpinLattice
