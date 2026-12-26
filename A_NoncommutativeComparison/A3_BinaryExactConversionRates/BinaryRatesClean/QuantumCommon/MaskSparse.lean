import QuantumCommon.MaskPartition

/-! A finite interpolation with at most one interior coordinate. Filling
entries one at a time avoids any nonzero assumption on the original data. -/
namespace QuantumCommon
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sparse_fill (x : ι → ℝ) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι)
    {z : ℝ} (hl : (∏ i, x i) ≤ z) (hu : z ≤ ∏ i ∈ Sᶜ, x i) :
    ∃ (b : ι → ℝ) (E : Finset ι), E.card ≤ 1 ∧
      (∀ i, x i ≤ b i ∧ b i ≤ 1) ∧ (∀ i, i ∉ S → b i = x i) ∧
      (∀ i, i ∉ E → b i = x i ∨ b i = 1) ∧ (∏ i, b i) = z := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [compl_empty] at hu
    exact ⟨x,∅,by simp,fun i => ⟨le_rfl,(h i).2⟩,fun _ _ => rfl,
      fun _ _ => Or.inl rfl,le_antisymm hl hu⟩
  | @insert j T hj ih =>
    by_cases hz : z ≤ ∏ i ∈ Tᶜ, x i
    · obtain ⟨b,E,hE,hb,ho,he,hprod⟩ := ih hz
      exact ⟨b,E,hE,hb,fun i hi => ho i (fun g => hi (mem_insert_of_mem g)),he,hprod⟩
    let U := (insert j T)ᶜ
    let u := ∏ i ∈ U, x i
    have hU : j ∉ U := by simp [U]
    have he : Tᶜ = insert j U := by
      ext i
      by_cases hi : i = j
      · simp [hi,hj]
      · simp [U,hi]
    have hlt : x j * u < z := by
      have hlt := lt_of_not_ge hz
      rw [he, prod_insert hU] at hlt
      exact hlt
    have hzpos : 0 < z := (prod_nonneg (s := Tᶜ) (f := x) (fun i _ => (h i).1)).trans_lt
      (lt_of_not_ge hz)
    have hup : 0 < u := hzpos.trans_le hu
    let t := z/u
    have htx : x j ≤ t := (le_div_iff₀ hup).mpr hlt.le
    have ht1 : t ≤ 1 := (div_le_one hup).mpr hu
    let b := fun i => if i = j then t else if i ∈ T then 1 else x i
    refine ⟨b,{j},by simp,?_,?_,?_,?_⟩
    · intro i
      by_cases hi : i = j
      · subst i
        simpa only [b,ite_true] using And.intro htx ht1
      · by_cases hiT : i ∈ T <;> simp [b,hi,hiT,(h i).2]
    · intro i hi
      simp only [mem_insert, not_or] at hi
      simp [b,hi.1,hi.2]
    · intro i hi
      have hij : i ≠ j := by simpa using hi
      by_cases hiT : i ∈ T <;> simp [b,hij,hiT]
    · have hT : ∏ i ∈ T, b i = 1 := by
        apply prod_eq_one
        intro i hi
        have hij : i ≠ j := by rintro rfl; exact hj hi
        simp [b,hij,hi]
      have hb : ∏ i ∈ U, b i = u := by
        refine prod_congr rfl fun i hi => ?_
        simp only [U,mem_compl,mem_insert,not_or] at hi
        simp [b,hi.1,hi.2]
      rw [← prod_mul_prod_compl T b,hT,one_mul,he,prod_insert hU,hb]
      simpa [b,t] using div_mul_cancel₀ z hup.ne'

theorem sparse_partition (x : ι → ℝ) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι)
    {z : ℝ} (hl : (∏ i, x i) ≤ z)
    (hu : z ≤ min (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i)) :
    ∃ (a b : ι → ℝ) (E : Finset ι), E.card ≤ 1 ∧
      (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, b i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i, min (a i) (b i) = x i) ∧ (∀ i, i ∉ E → a i = 1 ∨ b i = 1) ∧
      min (∏ i, a i) (∏ i, b i) = z := by
  obtain ⟨b,E,hE,hb,ho,he,hprod⟩ := sparse_fill x h S hl (le_min_iff.mp hu).2
  let a := fun i => if b i = x i then 1 else x i
  refine ⟨a,b,E,hE,?_,fun i => ⟨(h i).1.trans (hb i).1,(hb i).2⟩,?_,?_,?_⟩
  · intro i
    unfold a
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact h i
  · intro i
    by_cases hi : b i = x i
    · simp [a,hi,(h i).2]
    · simp [a,hi,(hb i).1]
  · intro i hi
    rcases he i hi with hi | hi
    · exact Or.inl (ite_eq_left hi)
    · exact Or.inr hi
  · have hle : (∏ i ∈ S, x i) ≤ ∏ i, a i := by
      have h1 : ∏ i ∈ Sᶜ, a i = 1 := prod_eq_one fun i hi => ite_eq_left (ho i (mem_compl.mp hi))
      rw [← prod_mul_prod_compl S a,h1,mul_one]
      refine prod_le_prod₀ (fun i _ => (h i).1) fun i _ => ?_
      unfold a
      split
      · exact (h i).2
      · exact le_rfl
    rw [hprod,min_eq_right ((le_min_iff.mp hu).1.trans hle)]

end QuantumCommon