import TopWeight

noncomputable section
namespace LieMemory
open Module
variable {ι E : Type} [LinearOrder ι] [AddCommGroup E] [Module ℂ E]

theorem initial_power (A : ι → End ℂ E) (i : ι) (l : List ι)
    (hs : l.Pairwise (· ≤ ·)) (hl : ∀ j ∈ l, i ≤ j) :
    ∃ B : End ℂ E, operatorWord A l = (A i)^(l.count i) * B := by
  induction l with
  | nil => exact ⟨1,by simp [operatorWord]⟩
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      obtain ⟨B,hB⟩ := ih (List.pairwise_cons.mp hs).2 (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      refine ⟨B,?_⟩
      rw [operatorWord,hB,List.count_cons_self,pow_succ',mul_assoc]
    · have hn : i ∉ j::l := by
        intro hm
        rcases List.mem_cons.mp hm with h'|hm
        · exact h h'.symm
        exact h (le_antisymm ((List.pairwise_cons.mp hs).1 _ hm) (hl _ List.mem_cons_self))
      exact ⟨operatorWord A (j::l),by rw [List.count_eq_zero_of_not_mem hn,pow_zero,one_mul]⟩

theorem ordered_power_zero (A : ι → End ℂ E) (i : ι) (l : List ι) {m : ℕ}
    (hs : l.Pairwise (· ≤ ·)) (nil : (A i)^(m+1)=0) (hm : m < l.count i) :
    operatorWord A l = 0 := by
  induction l with
  | nil => simp at hm
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      have hi : ∀ a ∈ i :: l, i ≤ a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact le_rfl
        exact (List.pairwise_cons.mp hs).1 _ h
      obtain ⟨B,hB⟩ := initial_power A i (i::l) hs hi
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ (i::l).count i from hm)
      rw [hB,hk,pow_add,nil,zero_mul,zero_mul]
    · have le : m < l.count i := by simpa [List.count_cons,h,Ne.symm h] using hm
      rw [operatorWord,ih (List.pairwise_cons.mp hs).2 le,mul_zero]

def countedWords (ω : ι → ℝ) (m : ℕ) :=
  {l : List ι // l.Pairwise (· ≤ ·) ∧ (∀ i ∈ l, ω i < 0) ∧ ∀ i, ω i < 0 → l.count i ≤ m}

def countedPowers (ω : ι → ℝ) (m : ℕ) (l : countedWords ω m)
    (i : {j // ω j < 0}) : Fin (m+1) :=
  ⟨l.val.count i.val,Nat.lt_succ_of_le (l.property.2.2 i.val i.property)⟩

theorem countedPowers_injective (ω : ι → ℝ) (m : ℕ) :
    Function.Injective (countedPowers ω m) := by
  intro l r eq
  apply Subtype.ext
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) l.property.1 r.property.1 ?_
  apply List.perm_iff_count.mpr
  intro i
  by_cases h : ω i < 0
  · exact congrArg Fin.val (congrFun eq ⟨i,h⟩)
  rw [List.count_eq_zero_of_not_mem (fun m => h (l.property.2.1 i m)),
    List.count_eq_zero_of_not_mem (fun m => h (r.property.2.1 i m))]

theorem counted_cyclic_span {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ}
    {v : E} {hi lo : ℝ} {m : ℕ}
    (cl : bracketSpan A) (mono : Monotone ω) (fr : frequency Z A ω)
    (bd : spectralBounds Z lo hi) (top : weight Z v hi)
    (joint : ∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v)
    (nil : ∀ i, ω i < 0 → (A i)^(m+1) = 0) :
    cyclic A v ≤ Submodule.span ℂ
      (Set.range fun l : countedWords ω m => operatorWord A l.val v) := by
  let S := Submodule.span ℂ (Set.range fun l : countedWords ω m => operatorWord A l.val v)
  have lower (l : List ι) (hs : l.Pairwise (· ≤ ·)) (neg : ∀ i ∈ l, ω i < 0) :
      operatorWord A l v ∈ S := by
    by_cases hn : operatorWord A l v = 0
    · rw [hn]; exact S.zero_mem
    have bound (i : ι) (hi : ω i < 0) : l.count i ≤ m := by
      by_contra! h
      exact hn (by rw [ordered_power_zero A i l hs (nil i hi) h,LinearMap.zero_apply])
    exact Submodule.subset_span ⟨⟨l,hs,neg,bound⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  apply order_words A cl v S _ l
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact lower [] hw (by simp)
  | append_singleton w i ih =>
    have hp := List.pairwise_append.mp hw
    rcases lt_or_ge (ω i) 0 with hi|hi
    · apply lower _ hw
      intro j hj
      rcases List.mem_append.mp hj with m|m
      · exact (mono (hp.2.2 j m i (by simp))).trans_lt hi
      · rwa [List.mem_singleton.mp m]
    obtain ⟨z,e⟩ := upper_scalar fr bd top joint i hi
    rw [word_append,operatorWord,operatorWord,mul_one,mul_apply_eq_comp,e,map_smul]
    exact S.smul_mem z (ih hp.1)

variable [Fintype ι]

theorem cyclic_multiplicity {Z : End ℂ E} {A : ι → End ℂ E} {ω : ι → ℝ}
    {v : E} {hi lo : ℝ} {m : ℕ}
    (cl : bracketSpan A) (mono : Monotone ω) (fr : frequency Z A ω)
    (bd : spectralBounds Z lo hi) (top : weight Z v hi)
    (joint : ∀ i, ω i = 0 → ∃ z : ℂ, A i v = z • v)
    (nil : ∀ i, ω i < 0 → (A i)^(m+1) = 0) :
    finrank ℂ (cyclic A v) ≤ (m+1) ^ Fintype.card {i // ω i < 0} := by
  let f := countedPowers ω m
  have inj := countedPowers_injective ω m
  let _ : Fintype (countedWords ω m) := Fintype.ofInjective f inj
  let g : countedWords ω m → E := fun l => operatorWord A l.val v
  have inc := counted_cyclic_span cl mono fr bd top joint nil
  let _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  refine (Submodule.finrank_mono inc).trans ((finrank_range_le_card g).trans ?_)
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem simple_dimension [FiniteDimensional ℂ E] {Z : End ℂ E} {A : ι → End ℂ E}
    {ω : ι → ℝ} {hi lo : ℝ} {m : ℕ}
    (cl : bracketSpan A) (mono : Monotone ω) (fr : frequency Z A ω)
    (bd : spectralBounds Z lo hi) (top : Z.HasEigenvalue (hi : ℂ))
    (com : ∀ i, ω i = 0 → ∀ j, ω j = 0 → Commute (A i) (A j))
    (nil : ∀ i, ω i < 0 → (A i)^(m+1) = 0)
    (irr : ∀ U : Submodule ℂ E, (∀ i, ∀ x ∈ U, A i x ∈ U) → U = ⊥ ∨ U = ⊤) :
    finrank ℂ E ≤ (m+1) ^ Fintype.card {i // ω i < 0} := by
  obtain ⟨v,hv,e,joint⟩ := highest_line fr top com
  have bound := cyclic_multiplicity cl mono fr bd e joint nil
  rw [cyclic_top hv irr,finrank_top] at bound
  exact bound

end LieMemory
