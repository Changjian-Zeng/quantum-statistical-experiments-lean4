import SpliceCut

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}

open Filter Topology
variable {n j : ℕ → ℕ} {x : ℝ}


def position (x : ℝ) := max 0 (min 1 (3*x-1))

def parameter (n j : ℕ) := position (j / (n:ℝ))

theorem position_mem (x : ℝ) : position x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem position_left {x : ℝ} (h : x ≤ 1/3) : position x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem position_right {x : ℝ} (h : 2/3 ≤ x) : position x = 1 := by
  rw [position,min_eq_left (by linarith : 1 ≤ 3*x-1),max_eq_right zero_le_one]

theorem parameter_left {n j m : ℕ} (hn : 3*m ≤ n) (hj : j < m) :
    parameter n j = 0 := by
  apply position_left
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ h (by norm_num : (0:ℝ) < 3),one_mul]
  exact_mod_cast (show j * 3 ≤ n by omega)

theorem parameter_right {n j m : ℕ} (hn : 3*m ≤ n) (hj : n < j+m) (hj' : j ≤ n) :
    parameter n j = 1 := by
  apply position_right
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 3) h]
  exact_mod_cast (show 2*n ≤ j*3 by omega)

structure Sample (n j : ℕ → ℕ) (x : ℝ) : Prop where
  large : Tendsto n atTop atTop
  point : Tendsto (fun k => (j k : ℝ) / n k) atTop (𝓝 x)
  bound : ∀ k, j k ≤ n k
  interval : x ∈ Set.Icc (0:ℝ) 1

theorem uniform (P : ∀ n, Fin (n+1) → Prop)
    (h : ∀ n j x, (s : Sample n j x) →
      ∀ᶠ k in atTop, P (n k) ⟨j k,Nat.lt_succ_of_le (s.bound k)⟩) :
    ∀ᶠ n in atTop, ∀ t, P n t := by
  by_contra bad
  have b : ∃ᶠ n in atTop, ∃ t, ¬ P n t := by
    intro h
    apply bad
    filter_upwards [h] with n hn
    exact fun t => by_contra fun q => hn ⟨t,q⟩
  obtain ⟨n,hn,e⟩ := extraction_of_frequently_atTop b
  choose t ht using e
  have y (k : ℕ) : ((t k).val : ℝ) / n k ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast (show (t k).val ≤ n k by omega)
  obtain ⟨x,hx,f,hf,lim⟩ := isCompact_Icc.tendsto_subseq y
  have s : Sample (n ∘ f) (fun k => (t (f k)).val) x :=
    ⟨hn.tendsto_atTop.comp hf.tendsto_atTop,lim,fun k => Nat.le_of_lt_succ (t (f k)).isLt,hx⟩
  obtain ⟨k,hk⟩ := (h _ _ _ s).exists
  exact ht (f k) hk

theorem Sample.shift_ratio (s : Sample n j x) (m : ℕ) :
    Tendsto (fun k => ((j k + m : ℕ):ℝ) / n k) atTop (𝓝 x) ∧
    Tendsto (fun k => ((j k - m : ℕ):ℝ) / n k) atTop (𝓝 x) := by
  have z : Tendsto (fun k => (m : ℝ) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp s.large)
  constructor
  · simpa [add_div] using s.point.add z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun k => (j k:ℝ)/n k - (m:ℝ)/n k) atTop (𝓝 x) by
      simpa using s.point.sub z) s.point
  · intro k
    dsimp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show j k ≤ j k - m + m by omega)
  intro k
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)

theorem Sample.plus (s : Sample n j x) (m : ℕ) :
    Tendsto (fun k => parameter (n k) (j k + m)) atTop (𝓝 (position x)) :=
  (show Continuous position by unfold position; fun_prop).continuousAt.tendsto.comp (s.shift_ratio m).1

theorem Sample.minus (s : Sample n j x) (m : ℕ) :
    Tendsto (fun k => parameter (n k) (j k - m)) atTop (𝓝 (position x)) :=
  (show Continuous position by unfold position; fun_prop).continuousAt.tendsto.comp (s.shift_ratio m).2

end FlagSplice
