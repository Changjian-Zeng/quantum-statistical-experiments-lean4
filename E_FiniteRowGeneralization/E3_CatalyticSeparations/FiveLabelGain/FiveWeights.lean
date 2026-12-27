import QuantumCommon.Core

namespace FiveLabelGain

abbrev G := Fin 5
abbrev Src := Unit ⊕ G
abbrev Tgt := Fin 2
abbrev Row := Unit ⊕ (G × Bool)
abbrev e : Src := .inl ()
abbrev f (g : G) : Src := .inr g

def kernel (b : ℝ) (s t : G) : ℝ :=
  b + if s = t then 1 - 5 * b else 0

theorem kernel_sum (b : ℝ) (t : G) : ∑ s, kernel b s t = 1 := by
  simp [kernel, Finset.sum_add_distrib, G]

def K : G → G → ℝ := kernel ((1 / 400 : ℚ) : ℝ)
def T : G → G → ℝ := kernel ((9 / 8000 : ℚ) : ℝ)
def U : G → G → ℝ := kernel ((889 / (1600 * 396) : ℚ) : ℝ)
def tau (s t : G) : ℝ := K s t * ((100 / 99 : ℚ) : ℝ)
def w : ℝ := ((23 / 50 : ℚ) : ℝ)

theorem K_pos (s g : G) : 0 < K s g := by
  unfold K kernel
  split <;> norm_num

@[simp] theorem K_same (g : G) : K g g = 99 / 100 := by norm_num [K, kernel]
@[simp] theorem sum_K (g : G) : ∑ t, K t g = 1 := kernel_sum _ _
@[simp] theorem sum_T (t : G) : ∑ s, T s t = 1 := kernel_sum _ _
@[simp] theorem sum_U (t : G) : ∑ s, U s t = 1 := kernel_sum _ _

@[simp] theorem T_sum (s : G) : ∑ t, T s t = 1 := by
  have h (t : G) : T s t = T t s := by simp [T, kernel, eq_comm]
  simp_rw [h]
  exact sum_T _

theorem TK (s g : G) :
    ∑ t, T s t * K t g = 9 / 8000 + (1 - 5 * (9 / 8000)) * K s g := by
  have h (t : G) : T s t * K t g = 9 / 8000 * K t g +
      if s = t then (1 - 5 * (9 / 8000)) * K t g else 0 := by
    norm_num [T, kernel, add_mul, ite_mul]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_K]
  simp

theorem mass (s g : G) :
    (∑ t, T s t * K t g) + (U s g - tau s g / 2) * K g g +
      (if s = g then 1 - K g g else 0) = 3 / 2 * K s g := by
  rw [TK, K_same]
  unfold tau U K kernel
  split <;> norm_num

theorem scale (s g : G) : tau s g * K g g = K s g := by
  rw [K_same, tau]
  push_cast
  ring

structure Amplitudes where
  a : G → G → ℝ
  c : G → G → ℝ
  d : G → G → ℝ
  b : G → G → ℝ
  a_sq (s t : G) : a s t ^ 2 = T s t
  ac (s t : G) : a s t * c s t = tau s t * w
  d_sq (s t : G) : d s t ^ 2 = U s t - tau s t / 2
  cb_sq (s t : G) : c s t ^ 2 + b s t ^ 2 = tau s t / 2

theorem T_pos (s t : G) : 0 < T s t := by
  unfold T kernel
  split <;> norm_num

theorem amplitudes_exist : Nonempty Amplitudes := by
  let a (s t : G) := Real.sqrt (T s t)
  let c (s t : G) := tau s t * w / a s t
  let d (s t : G) := Real.sqrt (U s t - tau s t / 2)
  let b (s t : G) := Real.sqrt (tau s t / 2 - c s t ^ 2)
  have a_sq (s t : G) : a s t ^ 2 = T s t := Real.sq_sqrt (T_pos s t).le
  refine ⟨a, c, d, b, a_sq, ?_, ?_, ?_⟩
  · intro s t
    unfold c a
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (T_pos s t)).ne']
  · intro s t
    apply Real.sq_sqrt
    unfold U tau K kernel
    split <;> norm_num
  · intro s t
    have h : 0 ≤ tau s t / 2 - c s t ^ 2 := by
      unfold c
      rw [div_pow, a_sq]
      unfold T tau K w kernel
      split <;> norm_num
    unfold b
    rw [Real.sq_sqrt h]
    ring

end FiveLabelGain
