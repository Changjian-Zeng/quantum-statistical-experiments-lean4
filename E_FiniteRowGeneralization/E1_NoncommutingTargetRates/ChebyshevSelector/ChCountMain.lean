import ChCountSystem
import ChSelector

namespace ChebyshevSelector
open Polynomial Real Finset

variable {D : Type} [DecidableEq D] [Fintype D] {d m K L g : ℕ}
  {c : ℕ → ℝ[X]} {b r : ℝ}

structure CountMain (D : Type) [DecidableEq D] (m K L d : ℕ) (c : ℕ → ℝ[X]) where
  n : Finset D → ℕ
  col : ∀ S, Fin (n S + 1) → Finset D → ℝ
  low : ∀ S, S.card ≤ L → ∀ i, Low (K+(K+d)) (col S i)
  off : ∀ S i U, ¬ S ⊆ U → col S i U = 0
  coeff : ∀ S, S.card ≤ L → ∀ U, ∑ i, (col S i U)^2 =
    if S ⊆ U then (SelectP m K).eval (U.card:ℝ) * (c S.card).eval (U.card:ℝ) else 0
  first : ∀ S, S.card < L → col S 0 S = 1
  rest : ∀ S (i : Fin (n S)), col S i.succ S = 0

theorem count_main (h : Selector m K L c) (hm : 2*K ≤ m) (hl : L ≤ K)
    (hD : Fintype.card D = m) (hd : ∀ s ≤ L, (c s).natDegree ≤ d) :
    Nonempty (CountMain D m K L d c) := by
  let z := fun S : Finset D => if S.card ≤ L then SelectP m K * c S.card else 0
  have hz (S : Finset D) (t : ℝ) (ht : t ∈ Set.Icc (S.card:ℝ) (Fintype.card D)) :
      0 ≤ (z S).eval t := by
    unfold z
    split
    · next hs => exact (selector_effects h hm hs).1 t ht.1 (hD ▸ ht.2)
    simp
  choose n col hlow he hf hr ho using fun S => selected_columns S (z S) (hz S)
  refine ⟨n,col,?_,ho,?_,?_,hr⟩
  · intro S hs i
    apply (hlow S i).mono
    rw [show z S = _ from ite_eq_left hs]
    exact Nat.add_le_add (hs.trans hl)
      ((selector_effects h hm hs).2.1.trans (Nat.add_le_add_left (hd _ hs) K))
  · intro S hs U
    rw [he,show z S = _ from ite_eq_left hs,eval_mul]
  intro S hs
  rw [hf,show z S = _ from ite_eq_left hs.le,
    (selector_effects h hm hs.le).2.2 hs (hs.trans_le hl),sqrt_one]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem CountMain.sum (h : CountMain D m K L d c) (U : Finset D) (E : V) :
    (∑ s ∈ range (L+1), ∑ S : CountBlock D s, ∑ i, (h.col S.val i U)^2 • E) =
      ∑ s ∈ range (L+1), ∑ _S ∈ U.powersetCard s,
        ((SelectP m K).eval (U.card:ℝ) * (c s).eval (U.card:ℝ)) • E := by
  refine sum_congr rfl fun s hs => ?_
  refine Eq.trans ?_ (count_block_sum U s (fun _ =>
    ((SelectP m K).eval (U.card:ℝ) * (c s).eval (U.card:ℝ)) • E))
  refine sum_congr rfl fun S _ => ?_
  have he := (mem_powersetCard.mp S.property).2
  have hl : S.val.card ≤ L := he.le.trans (Nat.le_of_lt_succ (mem_range.mp hs))
  rw [← sum_smul,h.coeff S.val hl,he,ite_smul,zero_smul]

theorem CountMain.extra (h : CountMain D m K L d c) (U : Finset D)
    (A : Finset D × Finset D → V) (g : ℕ) :
    (∑ x ∈ countPairs univ L g, if x.2 ⊆ U then
      ∑ i, (h.col x.1 i U)^2 • A x else 0) =
    ∑ x ∈ countPairs univ L g, if x.1 ∪ x.2 ⊆ U then
      ((SelectP m K).eval (U.card:ℝ) * (c x.1.card).eval (U.card:ℝ)) • A x else 0 := by
  refine sum_congr rfl fun x hx => ?_
  have hl := (count_mem.mp hx).2.2.1
  rw [← sum_smul,h.coeff x.1 hl.le]
  by_cases hs : x.1 ⊆ U <;> by_cases hr : x.2 ⊆ U <;> simp [union_subset_iff,hs,hr]

end ChebyshevSelector
