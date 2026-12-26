import QuantumCommon.SharedWeight
import QuantumCommon.PairPower
import QuantumCommon.MaskCompare
import QuantumCommon.Subtrace
import QuantumCommon.EdgeLimit

noncomputable section
namespace QuantumCommon
open QCert Matrix Filter
open scoped ComplexOrder
variable {I : Type} [Fintype I] {p d : I → ℝ}

/-- Includes empty common support. The empty word at n=0 need not vanish. -/
theorem overlap_root_closed (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    {w : ℕ → ℝ} (hs : ∀ n, overlap p d n ≤ w n ∧ w n ≤ 2 * overlap p d n) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, (∀ t ∈ Set.Icc (0:ℝ) 1, pressure p d s ≤ pressure p d t) ∧
      Tendsto (fun n : ℕ => (w n) ^ (1 / (n:ℝ))) atTop (nhds (pressure p d s)) := by
  by_cases hn : ∃ i, 0 < p i
  · obtain ⟨s,h₁,h₂,_,h₃⟩ := edge_overlap_limit hp hn hd
    exact ⟨s,h₁,h₂,h₃ w hs⟩
  push Not at hn
  have he (i : I) : p i = 0 := le_antisymm (hn i) (hp i)
  have ho (k : ℕ) : overlap p d (k+1) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    change I × IxPow I k at x
    change p x.1 * wordWeight p k x.2 * _ = 0
    rw [he,zero_mul,zero_mul]
  refine ⟨0,⟨le_rfl,zero_le_one⟩,by simp [pressure,he],?_⟩
  simp only [pressure, he, zero_mul, Finset.sum_const_zero]
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hw := hs (k+1)
  rw [ho,mul_zero] at hw
  rw [le_antisymm hw.2 hw.1, Real.zero_rpow (by positivity : (1:ℝ)/((↑(k+1:ℕ)):ℝ) ≠ 0)]

variable [DecidableEq I] {A B V : Sq I} {a b : I → ℝ}

theorem pair_sandwich (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) (n : ℕ) :
    let O := overlap (sharedWeight (colMass V) a b) (sharedRatio a b) n
    O ≤ maximalMass A B n ∧ maximalMass A B n ≤ 2 * O := by
  obtain ⟨hv',ea',eb',hc⟩ := tensor_pair_coordinates hv ea eb n
  have h := mask_compare hv' (weight_nn ha n) (weight_nn hb n) ea' eb'
  have hcol : colMass (tpow V n) = wordWeight (colMass V) n := funext hc
  dsimp only at h ⊢
  rw [hcol] at h
  rw [shared_overlap_eq (fun i => (colMass_pos hv i).le) ha hb]
  exact h

theorem pair_root_formula (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    let P := pressure (sharedWeight (colMass V) a b) (sharedRatio a b)
    ∃ s ∈ Set.Icc (0:ℝ) 1, commonRoot A B = P s ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, P s ≤ P t) ∧
      Tendsto (fun n : ℕ => (maximalMass A B n) ^ (1 / (n:ℝ))) atTop (nhds (commonRoot A B)) := by
  obtain ⟨s,hs,hmin,hlim⟩ := overlap_root_closed
    (sharedWeight_nonneg (fun i => (colMass_pos hv i).le) a b) (sharedRatio_pos a b)
    (pair_sandwich hv ha hb ea eb)
  refine ⟨s,hs,hlim.limUnder_eq,hmin,?_⟩
  unfold commonRoot
  rw [hlim.limUnder_eq]
  exact hlim

end QuantumCommon
