import AcoRoute

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I K S L : Type} [Fintype I] [Fintype K] [Fintype S] [Fintype L]
    [DecidableEq I] [DecidableEq K] [DecidableEq L]

def links (w : I → I → S → ℝ) (π : I → I → S → Equiv.Perm K)
    (tag : S → K → L) (e : I × I × S × L) (rt : ℝ → ℝ := Real.sqrt) : Sq (I × K) :=
  route e.1 e.2.1 (π e.1 e.2.1 e.2.2.1) (tag e.2.2.1) e.2.2.2 (w e.1 e.2.1 e.2.2.1) rt

theorem links_tp (w : I → I → S → ℝ) (π : I → I → S → Equiv.Perm K)
    (tag : S → K → L) (hw : ∀ x y s, 0 ≤ w x y s)
    (hs : ∀ x, ∑ y, ∑ s, w x y s = 1) :
    ∑ e, (links w π tag e)ᴴ * links w π tag e = 1 := by
  ext i j
  simp only [Matrix.sum_apply,links, Fintype.sum_prod_type,route_gram _ _ _ _ _ _ (hw _ _ _)]
  by_cases h : i = j
  · subst j
    simp [ite_and, ← Complex.ofReal_sum,hs]
  · simp [h]

theorem links_eval (w : I → I → S → ℝ) (π : I → I → S → Equiv.Perm K)
    (tag : S → K → L) (hw : ∀ x y s, 0 ≤ w x y s)
    (A : Sq (I × K)) (i j : I × K) :
    (∑ e, links w π tag e * A * (links w π tag e)ᴴ) i j =
      if i.1 = j.1 then ∑ x, ∑ s, (w x i.1 s : ℂ) *
        (if tag s i.2 = tag s j.2 then
          A (x,π x i.1 s i.2) (x,π x i.1 s j.2) else 0) else 0 := by
  simp only [Matrix.sum_apply,links,Fintype.sum_prod_type,route_value _ _ _ _ _ _ (hw _ _ _)]
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem i.1 (mem_univ _)]
  · rw [ite_sum_zero]
    apply sum_congr rfl
    intro s _
    rw [sum_eq_single_of_mem (tag s i.2) (mem_univ _)]
    · by_cases a : i.1 = j.1 <;> by_cases b : tag s i.2 = tag s j.2 <;>
        simp [a,b,Ne.symm]
    · intro t _ ne
      simp [ne.symm]
  · intro y _ ne
    simp [ne.symm]

theorem exact_routing {T : Type} {A B : T → Sq (I × K)}
    (w : I → I → S → ℝ) (π : I → I → S → Equiv.Perm K)
    (tag : S → K → L) (hw : ∀ x y s, 0 ≤ w x y s)
    (hs : ∀ x, ∑ y, ∑ s, w x y s = 1)
    (hzero : ∀ r (i j : I × K), i.1 ≠ j.1 → B r i j = 0)
    (he : ∀ r y a b, (∑ x, ∑ s, (w x y s : ℂ) *
        (if tag s a = tag s b then A r (x,π x y s a) (x,π x y s b) else 0)) =
          B r (y,a) (y,b)) : Exact A B := by
  let f := (Fintype.equivFin (I × I × S × L)).symm
  let U := links w π tag
  have ht : ∑ i, (U (f i))ᴴ * U (f i) = 1 :=
    (Equiv.sum_comp f (fun i => (U i)ᴴ * U i)).trans (links_tp w π tag hw hs)
  refine ⟨⟨⟨_, U ∘ f⟩, ht⟩, fun r => ?_⟩
  change ∑ i, U (f i) * A r * (U (f i))ᴴ = B r
  rw [Equiv.sum_comp f (fun i => U i * A r * (U i)ᴴ)]
  ext ⟨y,a⟩ ⟨z,b⟩
  rw [links_eval w π tag hw]
  by_cases h : y = z
  · subst z; exact (ite_eq_left_of_eq_true _ _ (eq_true rfl)).trans (he r y a b)
  · exact (ite_eq_right_of_eq_false _ _ (eq_false h)).trans (hzero r _ _ h).symm

end ArithmeticCriticalObstruction

