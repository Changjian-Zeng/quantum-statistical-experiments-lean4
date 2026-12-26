import QuantumSpectral.Moment
import Mathlib.Topology.Order.DenselyOrdered

/-! Uniform estimates for the moment on the closed unit interval. -/
namespace QuantumSpectral
open Set

variable {I : Type} [Fintype I]

theorem moment_continuous (x y : I → ℝ) : Continuous (moment x y) := by
  unfold moment
  apply continuous_finsetSum
  intro i _
  by_cases h : 0 < x i ∧ 0 < y i
  · simp only [atomValue, h, and_self, ↓reduceIte]
    fun_prop
  · simp only [atomValue, h, ↓reduceIte]
    exact continuous_const

theorem interior (x y : I → ℝ) (small : ∃ t ∈ Icc (0 : ℝ) 1, moment x y t < 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, moment x y t < 1 := by
  obtain ⟨t,ht,low⟩ := small
  rw [← closure_Ioo zero_ne_one] at ht
  have op : IsOpen {s | moment x y s < 1} :=
    isOpen_lt (moment_continuous x y) continuous_const
  obtain ⟨s,hs,inside⟩ := mem_closure_iff.mp ht _ op low
  exact ⟨s,inside,hs⟩

private theorem damping (D : I → ℝ) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, (D i)^2 / (4*K) ≤ b := by
  let A i := D i ^ 2 / (4*b)
  have pos (i : I) (_ : i ∈ Finset.univ) : 0 ≤ A i := by unfold A; positivity
  let K := 1 + ∑ i, A i
  have hk : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg pos)
  refine ⟨K,hk,fun i => ?_⟩
  have h : A i ≤ K :=
    (Finset.single_le_sum pos (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have h' := (div_le_iff₀ (show 0 < 4*b by positivity)).mp h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h']

theorem margin (x y : I → ℝ) (big : ∀ t ∈ Icc (0 : ℝ) 1, 1 < moment x y t) :
    ∃ K : ℝ, 0 < K ∧ ∃ c : ℝ, 1 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ ∑ i, atomValue t (x i) (y i) *
        Real.exp (-((Real.log (x i) - Real.log (y i))^2 / (4*K))) := by
  obtain ⟨s,hs,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (moment_continuous x y).continuousOn
  have large := big s hs
  let b := Real.log (moment x y s) / 2
  have pos : 0 < b := half_pos (Real.log_pos large)
  obtain ⟨K,hk,h⟩ := damping (fun i => Real.log (x i) - Real.log (y i)) b pos
  refine ⟨K,hk,Real.exp b, Real.one_lt_exp_iff.mpr pos, fun t ht => ?_⟩
  have eq : Real.exp b = moment x y s * Real.exp (-b) := by
    calc
      _ = Real.exp (Real.log (moment x y s) + -b) := by unfold b; congr 1; ring
      _ = _ := by rw [Real.exp_add, Real.exp_log (zero_lt_one.trans large)]
  rw [eq]
  refine (mul_le_mul_of_nonneg_right (least ht) (Real.exp_pos _).le).trans ?_
  rw [moment, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (h i))) ?_
  unfold atomValue
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

end QuantumSpectral
