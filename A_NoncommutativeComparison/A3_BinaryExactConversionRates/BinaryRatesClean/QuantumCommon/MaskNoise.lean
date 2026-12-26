import QuantumErasure.Stochastic
import QuantumCommon.BinaryPTP

/-! Two private symbols and one shared erasure symbol. A common stochastic
channel can increase the erasure probabilities separately on each row. -/
noncomputable section
namespace QuantumCommon
open Matrix

def ternary (p q : ℝ) := binaryRows
  (diagonal ![1-(p:ℂ), (p:ℂ),0])
  (diagonal ![0,(q:ℂ),1-(q:ℂ)])

private theorem stay_probability {x p : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hxp : x ≤ p) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r * (1-x) = 1-p := by
  rcases hx.2.eq_or_lt with h | h
  · have he := le_antisymm hp.2 (h ▸ hxp)
    exact ⟨0, le_rfl, zero_le_one, by rw [he, zero_mul, sub_self]⟩
  · have hg : 0 < 1-x := sub_pos.mpr h
    exact ⟨(1-p)/(1-x), div_nonneg (sub_nonneg.mpr hp.2) hg.le,
      (div_le_one hg).mpr (sub_le_sub_left hxp 1), div_mul_cancel₀ _ hg.ne'⟩

private def letters (x y : ℝ) : Fin 2 → Fin 3 → ℝ := ![![1-x,x,0],![0,y,1-y]]

private theorem ternary_eq (x y : ℝ) :
    ternary x y = fun i => diagonal (fun j => (letters x y i j : ℂ)) := by
  funext i
  fin_cases i <;> change diagonal _ = diagonal _ <;> congr 1 <;> funext j <;>
    fin_cases j <;> simp [letters]

theorem ternary_mono {x y p q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hxp : x ≤ p) (hyq : y ≤ q) :
    Exact (ternary x y) (ternary p q) := by
  obtain ⟨r,hr,hr',hrx⟩ := stay_probability hx hp hxp
  obtain ⟨s,hs,hs',hsy⟩ := stay_probability hy hq hyq
  let K : Fin 3 → Fin 3 → ℝ := ![![r,0,0],![1-r,1,1-s],![0,0,s]]
  have hn : ∀ j i, 0 ≤ K j i := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [K,hr,hr',hs,hs']
  have hsum : ∀ i, ∑ j, K j i = 1 := by
    intro i
    fin_cases i <;> simp [K,Fin.sum_univ_succ]
  have hrow (i : Fin 2) (j : Fin 3) : ∑ k, K j k * letters x y i k = letters p q i j := by
    fin_cases i <;> fin_cases j <;> simp [letters,K,Fin.sum_univ_succ] <;> linarith
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel K hn hsum
  rw [ternary_eq, ternary_eq]
  refine ⟨Φ, fun i => ?_⟩
  simp only [hΦ, hrow]

end QuantumCommon