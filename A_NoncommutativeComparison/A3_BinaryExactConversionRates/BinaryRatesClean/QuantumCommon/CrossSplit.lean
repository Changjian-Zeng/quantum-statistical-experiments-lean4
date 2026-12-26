import QuantumErasure.Stochastic

/-!
# Compression and reconstruction of a classical erasure experiment

Outside the distinguished symbol d, both laws may vanish, but they cannot both
be nonzero. The first channel classifies non-erased observations. The second
samples from the conditional law attached to the detected label. When a
success label has zero mass, its reconstruction law is the point mass at d.
-/

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem cross_except_total (z : ι → ℝ) (d : ι) (h : ∑ i, z i = 1) :
    (∑ i, (if i = d then 0 else z i)) = 1 - z d := by
  have he (i : ι) : (if i = d then 0 else z i) = z i - (if i = d then z i else 0) := by
    split <;> simp
  simp_rw [he, Finset.sum_sub_distrib, h]
  simp

/-- Column-stochastic compression and reconstruction with a single overlap site. -/
theorem cross_split_equiv (x y : ι → ℝ) (d : ι) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1)
    (hd : ∀ i, i ≠ d → x i = 0 ∨ y i = 0) (px : x d ≤ 1) (py : y d ≤ 1) :
    (∃ Φ : CPTPMap ι (Fin 3),
      Φ.apply (diagonal (fun i => (x i : ℂ))) = diagonal ![1-(x d : ℂ), (x d : ℂ), 0] ∧
      Φ.apply (diagonal (fun i => (y i : ℂ))) = diagonal ![0, (y d : ℂ), 1-(y d : ℂ)]) ∧
    (∃ Ψ : CPTPMap (Fin 3) ι,
      Ψ.apply (diagonal ![1-(x d : ℂ), (x d : ℂ), 0]) = diagonal (fun i => (x i : ℂ)) ∧
      Ψ.apply (diagonal ![0, (y d : ℂ), 1-(y d : ℂ)]) = diagonal (fun i => (y i : ℂ))) := by
  constructor
  · let label : ι → Fin 3 := fun i => if i = d then 1 else if x i = 0 then 2 else 0
    let K := fun (k : Fin 3) (i : ι) => if label i = k then (1 : ℝ) else 0
    have hn : ∀ k i, 0 ≤ K k i := by
      intro k i
      simp only [K]
      split <;> simp
    have hs : ∀ i, ∑ k, K k i = 1 := by intro i; simp [K]
    have x0 (i : ι) : K 0 i * x i = if i = d then 0 else x i := by
      by_cases h : i = d
      · simp [K, label, h]
      · by_cases g : x i = 0 <;> simp [K, label, h, g]
    have x2 (i : ι) : K 2 i * x i = 0 := by
      by_cases h : i = d
      · simp [K, label, h]
      · by_cases g : x i = 0 <;> simp [K, label, h, g]
    have mid (z : ι → ℝ) (i : ι) : K 1 i * z i = if i = d then z i else 0 := by
      by_cases h : i = d
      · simp [K, label, h]
      · by_cases g : x i = 0 <;> simp [K, label, h, g]
    have y0 (i : ι) : K 0 i * y i = 0 := by
      by_cases h : i = d
      · simp [K, label, h]
      · rcases hd i h with g|g <;> simp [K, label, h, g]
    have y2 (i : ι) : K 2 i * y i = if i = d then 0 else y i := by
      by_cases h : i = d
      · simp [K, label, h]
      · rcases hd i h with g|g <;> simp [K, label, h, g]
    obtain ⟨Φ, hΦ⟩ := QuantumErasure.stochastic_channel K hn hs
    refine ⟨Φ, ?_, ?_⟩
    · rw [hΦ]
      congr 1
      funext k
      fin_cases k <;> simp [x0, x2, mid, cross_except_total x d sx]
    · rw [hΦ]
      congr 1
      funext k
      fin_cases k <;> simp [y0, y2, mid, cross_except_total y d sy]
  · let atom := fun i => if i = d then (1 : ℝ) else 0
    let cond := fun (z : ι → ℝ) i =>
      if z d = 1 then atom i else (if i = d then 0 else z i) / (1 - z d)
    let K := fun i (k : Fin 3) => ![cond x i, atom i, cond y i] k
    have cp (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (pz : z d ≤ 1) (i : ι) : 0 ≤ cond z i := by
      unfold cond
      split
      · unfold atom
        split <;> simp
      · exact div_nonneg (by split; exact le_rfl; exact hz i) (sub_nonneg.mpr pz)
    have cs (z : ι → ℝ) (sz : ∑ i, z i = 1) (pz : z d ≤ 1) : (∑ i, cond z i) = 1 := by
      rcases pz.eq_or_lt with h | h
      · simp [cond, h, atom]
      · simp only [cond, h.ne, ↓reduceIte]
        rw [← Finset.sum_div, cross_except_total z d sz, div_self (sub_pos.mpr h).ne']
    have lift (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (sz : ∑ i, z i = 1) (pz : z d ≤ 1) (i : ι) :
        cond z i * (1 - z d) + atom i * z d = z i := by
      rcases pz.eq_or_lt with h | h
      · by_cases hi : i = d
        · simp [atom, hi, h]
        have hle : (if i = d then 0 else z i) ≤ ∑ j, (if j = d then 0 else z j) :=
          Finset.single_le_sum (f := fun j => if j = d then 0 else z j)
            (fun j _ => by split; exact le_rfl; exact hz j) (Finset.mem_univ i)
        rw [ite_eq_right hi, cross_except_total z d sz, h, sub_self] at hle
        simp [atom, hi, h, le_antisymm hle (hz i)]
      · simp only [cond, h.ne, ↓reduceIte, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
        by_cases hi : i = d <;> simp [atom, hi]
    have hn : ∀ i k, 0 ≤ K i k := by
      intro i k
      fin_cases k
      · exact cp x hx px i
      · change 0 ≤ atom i
        unfold atom
        split <;> simp
      · exact cp y hy py i
    have hs : ∀ k, ∑ i, K i k = 1 := by
      intro k
      fin_cases k
      · exact cs x sx px
      · simp [K, atom]
      · exact cs y sy py
    obtain ⟨Ψ, hΨ⟩ := QuantumErasure.stochastic_channel K hn hs
    refine ⟨Ψ, ?_, ?_⟩
    · have eq : (fun k : Fin 3 => ((![1 - x d, x d, 0] k : ℝ) : ℂ)) =
          ![1 - (x d : ℂ), (x d : ℂ), 0] := by
        funext k
        fin_cases k <;> simp
      rw [← eq, hΨ]
      congr 1
      funext i
      simp [Fin.sum_univ_succ, K, lift x hx sx px]
    · have eq : (fun k : Fin 3 => ((![0, y d, 1 - y d] k : ℝ) : ℂ)) =
          ![0, (y d : ℂ), 1 - (y d : ℂ)] := by
        funext k
        fin_cases k <;> simp
      rw [← eq, hΨ]
      congr 1
      funext i
      simp [Fin.sum_univ_succ, K, add_comm (atom i * y d), lift y hy sy py]

end QuantumCommon
