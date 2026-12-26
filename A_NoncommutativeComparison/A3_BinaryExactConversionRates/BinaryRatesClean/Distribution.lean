import LocalWindow
noncomputable section
namespace WindowBridge
open Real ConsumerShift ConsumerGrid Grid15
set_option maxHeartbeats 1200000

def prefixSum (f : ℤ → ℝ) : ℤ → ℝ
  | .ofNat n => ∑ k ∈ Finset.range n, f k
  | .negSucc n => -(∑ k ∈ Finset.range (n+1), f (Int.negSucc k))

theorem prefix_zero (f : ℤ → ℝ) : prefixSum f 0 = 0 := by
  change (∑ k ∈ Finset.range 0, f k) = 0
  simp

theorem prefix_step (f : ℤ → ℝ) (j : ℤ) :
    prefixSum f (j+1) = prefixSum f j + f j := by
  cases j with
  | ofNat n =>
    change prefixSum f (.ofNat (n+1)) = _
    simp [prefixSum, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by decide, prefix_zero]
      simp [prefixSum]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      simp only [prefixSum, Finset.sum_range_succ]
      ring

def slope (ε : ℝ) (j : ℤ) := max (-1:ℝ) (min 1 (1-j*ε))

theorem slope_range (ε : ℝ) (j : ℤ) : slope ε j ∈ Set.Icc (-1:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem slope_step {ε : ℝ} (he : 0 ≤ ε) (j : ℤ) :
    slope ε (j+1) ≤ slope ε j ∧ slope ε j - ε ≤ slope ε (j+1) := by
  unfold slope
  push_cast
  constructor
  · exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · rw [← max_sub_sub_right, ← min_sub_sub_right]
    exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))

def mass (h ε : ℝ) (j : ℤ) := exp (h * prefixSum (slope ε) j)
def accum (h ε : ℝ) (j : ℤ) := 1/(exp h-1) + prefixSum (mass h ε) j
def total (h ε : ℝ) (M : ℤ) := accum h ε M + mass h ε M / (1-exp (-h))
def distribution (h ε : ℝ) (M : ℤ) := cdf h (total h ε M) (accum h ε)

variable {h ε : ℝ} {M : ℤ}

theorem mass_pos (h ε : ℝ) (j : ℤ) : 0 < mass h ε j := exp_pos _

theorem mass_step (h ε : ℝ) (j : ℤ) :
    mass h ε (j+1) = mass h ε j * exp (h*slope ε j) := by
  rw [mass, mass, prefix_step, mul_add, exp_add]

theorem accum_step (h ε : ℝ) (j : ℤ) :
    accum h ε (j+1) = accum h ε j + mass h ε j := by
  rw [accum, accum, prefix_step, add_assoc]

theorem accum_mono (h ε : ℝ) : Monotone (accum h ε) :=
  monotone_int_of_le_succ fun j => by
    rw [accum_step]
    exact le_add_of_nonneg_right (mass_pos _ _ _).le

theorem left_tail (hh : 0 < h) (he : 0 ≤ ε) (j : ℤ) (hj : j ≤ 0) :
    accum h ε j = exp (j*h)/(exp h-1) ∧ mass h ε j = exp (j*h) := by
  induction j using Int.induction_on with
  | zero => simp [accum, mass, prefix_zero]
  | succ n _ => omega
  | pred n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    let i := -(n:ℤ)-1
    have si : slope ε i = 1 := by
      have hi : (i:ℝ) ≤ 0 := by exact_mod_cast hj
      rw [slope, min_eq_left (by nlinarith), max_eq_right (by norm_num)]
    have e : i+1 = -(n:ℤ) := by dsimp [i]; ring
    have r := mass_step h ε i
    rw [e,b,si,mul_one] at r
    have eq : exp ((-(n:ℤ):ℤ)*h) = exp ((i:ℝ)*h) * exp h := by
      rw [← exp_add, ← e]
      push_cast
      ring_nf
    rw [eq] at r a
    have mi := mul_right_cancel₀ (exp_pos h).ne' r.symm
    refine ⟨?_,mi⟩
    have c := accum_step h ε i
    rw [e,a,mi] at c
    change accum h ε i = _
    have ne := (sub_pos.mpr (one_lt_exp_iff.mpr hh)).ne'
    rw [show accum h ε i = exp ((i:ℝ)*h)*exp h/(exp h-1)-exp ((i:ℝ)*h) by linarith only [c]]
    change _ = exp ((i:ℝ)*h)/(exp h-1)
    field_simp
    ring

theorem right_tail (hh : 0 < h) (he : 0 ≤ ε) (hM : 2 ≤ (M:ℝ)*ε)
    (j : ℤ) (hj : M ≤ j) :
    total h ε M - accum h ε j = mass h ε M * exp (((M:ℝ)-j)*h)/(1-exp (-h)) ∧
    mass h ε j = mass h ε M * exp (((M:ℝ)-j)*h) := by
  induction j using Int.inductionOn' (b := M) with
  | zero =>
    simp [total]
  | pred k hk _ => omega
  | succ k hk ih =>
    obtain ⟨a,b⟩ := ih hk
    have sk : slope ε k = -1 := by
      have kl : (M:ℝ) ≤ k := by exact_mod_cast hk
      rw [slope, max_eq_left ((min_le_right _ _).trans (by nlinarith))]
    have ne := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hh))).ne'
    rw [accum_step, mass_step, sk,b, ← sub_sub, a]
    push_cast
    rw [show ((M:ℝ)-(k+1))*h = ((M:ℝ)-k)*h + -h by ring, exp_add]
    constructor
    · field_simp
      ring
    · rw [mul_neg_one, mul_assoc]

end WindowBridge
#print axioms WindowBridge.prefixSum
#print axioms WindowBridge.prefix_zero
#print axioms WindowBridge.prefix_step
#print axioms WindowBridge.slope
#print axioms WindowBridge.slope_range
#print axioms WindowBridge.slope_step
#print axioms WindowBridge.mass
#print axioms WindowBridge.accum
#print axioms WindowBridge.total
#print axioms WindowBridge.distribution
#print axioms WindowBridge.mass_pos
#print axioms WindowBridge.mass_step
#print axioms WindowBridge.accum_step
#print axioms WindowBridge.accum_mono
#print axioms WindowBridge.left_tail
#print axioms WindowBridge.right_tail
