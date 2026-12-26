import QuantumFlags.CommonChannel

/-! A word over five symbols is a subset of occupied positions together
with a four-symbol word on that subset. The encoding preserves exact masses. -/
noncomputable section
namespace QuantumFlags

private def writeMask (n : ℕ) (x : Σ s : Finset (Fin n), (↥s → Fin 4)) (i : Fin n) : Fin 5 :=
  if h : i ∈ x.1 then (x.2 ⟨i,h⟩).succ else 0

private theorem occupied (n : ℕ) (s : Finset (Fin n)) (v : ↥s → Fin 4) (i : Fin n) :
    writeMask n ⟨s,v⟩ i ≠ 0 ↔ i ∈ s := by
  by_cases h : i ∈ s <;> simp [writeMask,h]

def maskWord (n : ℕ) : (Σ s : Finset (Fin n), (↥s → Fin 4)) ≃ (Fin n → Fin 5) :=
  Equiv.ofBijective (writeMask n) (by
    constructor
    · rintro ⟨s,v⟩ ⟨t,w⟩ h
      have he : s = t := by
        ext i
        rw [← occupied n s v i, ← occupied n t w i, h]
      subst t
      have hw : v = w := by
        funext i
        simpa [writeMask,i.property] using congrFun h i
      rw [hw]
    · intro w
      let s := Finset.univ.filter fun i => w i ≠ 0
      have hn (i : ↥s) : w i ≠ 0 := (Finset.mem_filter.mp i.property).2
      refine ⟨⟨s,fun i => (w i).pred (hn i)⟩, ?_⟩
      funext i
      by_cases hi : w i = 0
      · have h : i ∉ s := by simp [s,hi]
        simp [writeMask,h,hi]
      · have h : i ∈ s := by simp [s,hi]
        simp [writeMask,h])

def flaggedLaw (p : ℝ) (a : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cons (1-p) (fun i => p * a i)

theorem mask_probability (n : ℕ) (p : ℝ) (a : Fin 4 → ℝ)
    (s : Finset (Fin n)) (v : ↥s → Fin 4) :
    wordLaw n (flaggedLaw p a) (maskWord n ⟨s,v⟩) =
      (p^s.card * (1-p)^(n-s.card)) * ∏ j, a (v j) := by
  let f := fun i => flaggedLaw p a (writeMask n ⟨s,v⟩ i)
  have onMask : ∏ i ∈ s, f i = p^s.card * ∏ j, a (v j) := by
    rw [← Finset.prod_coe_sort]
    have e (j : ↥s) : f j = p * a (v j) := by
      simp [f,writeMask,j.property,flaggedLaw]
    simp_rw [e]
    simp [Finset.prod_mul_distrib]
  have offMask : ∏ i ∈ sᶜ, f i = (1-p)^(n-s.card) := by
    calc
      _ = ∏ _i ∈ sᶜ, (1-p) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [f,writeMask,Finset.mem_compl.mp hi,flaggedLaw]
      _ = _ := by simp [Finset.card_compl]
  change ∏ i, f i = _
  rw [← Finset.prod_mul_prod_compl s, onMask, offMask, mul_right_comm]

theorem source_law (a : Fin 4 → ℝ) : sourceWeight a = flaggedLaw (4/15) a := by
  unfold sourceWeight flaggedLaw
  rw [show (1 : ℝ) - 4/15 = 11/15 by norm_num]

theorem target_law (a : Fin 4 → ℝ) : labelLaw a = flaggedLaw (11/15) a := by
  unfold labelLaw flaggedLaw
  rw [show (1 : ℝ) - 11/15 = 4/15 by norm_num]

end QuantumFlags
