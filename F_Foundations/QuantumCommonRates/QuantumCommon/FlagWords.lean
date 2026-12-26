import QuantumCommon.Pairs

/-! Exact compression of a consumable one-sided classical flag.
The null row is always unflagged. The flag is not returned. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

def flagLaw (δ : ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  ![![1-δ,δ],![1,0]] i

def flagSingle (δ : ℝ) (i : Fin 2) := diagLaw (flagLaw δ i)

def flagWords (δ : ℝ) (m : ℕ) (i : Fin 2) := tensorPowerMat (flagSingle δ i) m

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Only the distinguished atom has positive probability on the second
row. Conversion depends solely on the first row's masses at these atoms. -/
theorem flag_atom_iff (x : Fin 2 → ι → ℝ) (y : Fin 2 → κ → ℝ) (c : ι) (d : κ)
    (hx : ∀ i k, 0 ≤ x i k) (hy : ∀ i j, 0 ≤ y i j)
    (sx : ∀ i, ∑ k, x i k = 1) (sy : ∀ i, ∑ j, y i j = 1)
    (xc : ∀ k, x 1 k = if k = c then 1 else 0)
    (yd : ∀ j, y 1 j = if j = d then 1 else 0) :
    Exact (fun i => diagLaw (x i)) (fun i => diagLaw (y i)) ↔ x 0 c ≤ y 0 d := by
  have hc : x 0 c ≤ 1 := by
    rw [← sx 0]
    exact Finset.single_le_sum (fun k _ => hx 0 k) (Finset.mem_univ _)
  have prop (k : ι) (hk : x 1 k ≠ 0) : x 0 k = x 0 c * x 1 k := by
    by_cases h : k = c
    · simp [xc,h]
    · simp [xc,h] at hk
  have h := dominated_iff (x 1) (x 0) (y 1) (y 0) (x 0 c)
    (hx 1) (hx 0) (hy 1) (hy 0) (sx 1) (sx 0) (sy 1) (sy 0) (hx 0 c) hc prop
  constructor
  · rintro ⟨Φ,hΦ⟩
    simpa [yd] using (h.mp ⟨Φ,hΦ 1,hΦ 0⟩ d)
  · intro hd
    have hdom (j : κ) : x 0 c * y 1 j ≤ y 0 j := by
      by_cases he : j = d
      · simpa [yd,he] using hd
      · simpa [yd,he] using hy 0 j
    obtain ⟨Φ,h1,h0⟩ := h.mpr hdom
    refine ⟨Φ,fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1

private theorem flag_nn {δ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1) (i k : Fin 2) :
    0 ≤ flagLaw δ i k := by
  fin_cases i <;> fin_cases k <;> simp [flagLaw,h,h']

private theorem flag_sum (δ : ℝ) (i : Fin 2) : ∑ k, flagLaw δ i k = 1 := by
  fin_cases i <;> simp [flagLaw,Fin.sum_univ_two]

private theorem flag_base (δ : ℝ) (k : Fin 2) : flagLaw δ 1 k = if k = 0 then 1 else 0 := by
  fin_cases k <;> simp [flagLaw]

private theorem flag_product_base (δ : ℝ) (m : ℕ) (w : Fin m → Fin 2) :
    law (flagLaw δ 1) m w = if w = 0 then 1 else 0 := by
  by_cases hw : w = 0
  · simp [hw,law,flag_base]
  rw [ite_eq_right hw]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
  change w k ≠ 0 at hk
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [flag_base,hk])

private theorem flag_as_law (δ : ℝ) (m : ℕ) :
    flagWords δ m = fun i => diagLaw (law (flagLaw δ i) m) :=
  funext fun _ => law_diag _ _

theorem flag_words_unmarked (δ : ℝ) (m : ℕ) :
    law (flagLaw δ 0) m 0 = (1-δ)^m := by
  simp [law,flagLaw]

theorem flag_single_to_words {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (m : ℕ) :
    Exact (flagSingle ε) (flagWords δ m) ↔ 1 - ε ≤ (1 - δ)^m := by
  rw [flag_as_law]
  have h := flag_atom_iff (flagLaw ε) (fun i => law (flagLaw δ i) m) 0 0
    (flag_nn he he') (fun i => law_nonneg _ m (flag_nn hd hd' i))
    (flag_sum ε) (fun i => law_sum _ m (flag_sum δ i)) (flag_base ε) (flag_product_base δ m)
  rw [flag_words_unmarked] at h
  exact h

theorem flag_words_to_single {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (m : ℕ) :
    Exact (flagWords δ m) (flagSingle ε) ↔ (1 - δ)^m ≤ 1 - ε := by
  rw [flag_as_law]
  have h := flag_atom_iff (fun i => law (flagLaw δ i) m) (flagLaw ε) 0 0
    (fun i => law_nonneg _ m (flag_nn hd hd' i)) (flag_nn he he')
    (fun i => law_sum _ m (flag_sum δ i)) (flag_sum ε) (flag_product_base δ m) (flag_base ε)
  rw [flag_words_unmarked] at h
  exact h

/-- Each channel is common to both rows. This equivalence of experiments
does not provide a channel preserving or returning a side resource. -/
theorem flag_words_equiv (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (m : ℕ) :
    Exact (flagWords δ m) (flagSingle (1 - (1-δ)^m)) ∧
    Exact (flagSingle (1 - (1-δ)^m)) (flagWords δ m) := by
  have he := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hd') (sub_le_self _ hd) (n := m))
  have he' := sub_le_self (1:ℝ) (pow_nonneg (sub_nonneg.mpr hd') m)
  rw [flag_words_to_single he he' hd hd', flag_single_to_words he he' hd hd']
  simp

/-- Parameterization by probability of the null result. -/
def unmarkedFlag (s : ℝ) (i : Fin 2) := diagLaw (![![s,1-s],![1,0]] i)

theorem unmarked_flag_eq (s : ℝ) : unmarkedFlag s = flagSingle (1-s) := by
  funext i
  simp [unmarkedFlag, flagSingle, flagLaw]

theorem unmarked_single_to_words (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) :
    Exact (flagSingle (1-s)) (flagWords (1-t) m) ↔ s ≤ t^m := by
  rw [flag_single_to_words (sub_nonneg.mpr hs') (sub_le_self _ hs)
    (sub_nonneg.mpr ht') (sub_le_self _ ht)]
  simp

theorem unmarked_exact (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) :
    Exact (unmarkedFlag s) (fun i => tensorPowerMat (unmarkedFlag t i) m) ↔ s ≤ t^m := by
  rw [unmarked_flag_eq s,unmarked_flag_eq t]
  exact unmarked_single_to_words s hs hs' t ht ht' m

end QuantumCommon
