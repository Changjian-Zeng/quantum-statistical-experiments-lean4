import BlockDiagMemory.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace FlagCriteria
open Matrix Real Filter Topology BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 700000

def diagonalPair (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i => (w i:ℂ)

theorem diagonal_positive {w : Fin 2 → ℝ} (h : ∀ i, 0 ≤ w i) :
    0 ≤ diagonalPair w :=
  (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (h i))).nonneg

theorem diagonal_root {w : Fin 2 → ℝ} (h : ∀ i, 0 ≤ w i) :
    CFC.sqrt (diagonalPair w) = diagonalPair (fun i => √(w i)) := by
  apply (CFC.sqrt_eq_iff _ _ (diagonal_positive h) (diagonal_positive (fun _ => sqrt_nonneg _))).mpr
  rw [diagonalPair,diagonal_mul_diagonal,diagonalPair]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← sq,sq_sqrt (h i)]

theorem diagonal_overlap {w v : Fin 2 → ℝ} (h : ∀ i, 0 ≤ w i) (g : ∀ i, 0 ≤ v i) :
    rootFidelity (diagonalPair w) (diagonalPair v) = ∑ i, √(w i*v i) := by
  have e : diagonalPair (fun i => √(w i)) * diagonalPair v * diagonalPair (fun i => √(w i)) =
      diagonalPair (fun i => w i * v i) := by
    simp only [diagonalPair,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_right_comm,← Complex.ofReal_mul,← sq,sq_sqrt (h i),Complex.ofReal_mul]
  rw [rootFidelity,diagonal_root h,e,diagonal_root (fun i => mul_nonneg (h i) (g i)),
    diagonalPair,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re]

def bias (t : ℝ) (i : Fin 2) := (if i = 0 then exp t else exp (-t)) / (exp t + exp (-t))

theorem bias_pos (t : ℝ) (i : Fin 2) : 0 < bias t i := by
  unfold bias
  split <;> positivity

theorem bias_state (t : ℝ) : IsFaithfulState (diagonalPair (bias t)) := by
  constructor
  · exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr (bias_pos t i)
  rw [diagonalPair,trace_diagonal,← Complex.ofReal_sum,Fin.sum_univ_two]
  simp only [bias,ite_true,one_ne_zero,ite_false,← add_div,div_self (show exp t + exp (-t) ≠ 0
    by positivity),Complex.ofReal_one]

theorem bias_overlap (t : ℝ) :
    rootFidelity (diagonalPair (bias t)) (diagonalPair (bias (-t))) =
      2 / (exp t + exp (-t)) := by
  rw [diagonal_overlap (fun i => (bias_pos t i).le) (fun i => (bias_pos (-t) i).le)]
  have e (i : Fin 2) : √(bias t i * bias (-t) i) = 1 / (exp t + exp (-t)) := by
    unfold bias
    rw [neg_neg,add_comm (exp (-t)) (exp t),div_mul_div_comm]
    have g : (if i = 0 then exp t else exp (-t)) * (if i = 0 then exp (-t) else exp t) = 1 := by
      split <;> rw [← exp_add] <;> simp
    rw [g,← sq,sqrt_div zero_le_one,sqrt_one,sqrt_sq (by positivity)]
  rw [Fin.sum_univ_two,e,e]
  ring

def loss (t : ℝ) := -log (rootFidelity (diagonalPair (bias t)) (diagonalPair (bias (-t))))

theorem loss_bounds {t : ℝ} (h : 0 ≤ t) : t-log 2 ≤ loss t ∧ loss t ≤ t := by
  rw [loss,bias_overlap,log_div (by norm_num) (by positivity)]
  have lo := log_le_log (exp_pos t) (le_add_of_nonneg_right (exp_pos (-t)).le)
  have hi := log_le_log (show 0 < exp t + exp (-t) by positivity)
    (show exp t + exp (-t) ≤ 2 * exp t by linarith [exp_le_exp.mpr (neg_le_self h)])
  rw [log_exp] at lo
  rw [log_mul (by norm_num) (exp_pos t).ne',log_exp] at hi
  constructor <;> linarith

theorem loss_limit {A : ℝ} (h : 0 ≤ A) :
    Tendsto (fun n : ℕ => loss (A*√(n:ℝ)/2) / √(n:ℝ)) atTop (𝓝 (A/2)) := by
  have top : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => A/2 - log 2 / √(n:ℝ)) atTop (𝓝 (A/2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := A/2)).sub
      (tendsto_const_nhds.div_atTop top (a := log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < √(n:ℝ) := by positivity
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_eq_mul_div]
    exact (loss_bounds (by positivity)).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div]
    exact (loss_bounds (by positivity)).2

end FlagCriteria
