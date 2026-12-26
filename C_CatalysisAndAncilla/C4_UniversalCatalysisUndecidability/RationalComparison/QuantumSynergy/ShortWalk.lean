import MultiHypCatalysis.SixHypUndecidability
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A finite length bound for a shortest nonzero spanning product.
Tag prefixes and suffixes by the number of labels already seen. Their
pairings form a triangular matrix with a constant nonzero diagonal. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

namespace ShortWalk

variable {h d : ℕ} {K : Experiment h d} {w : List (Fin h)}

def Minimal (K : Experiment h d) (w : List (Fin h)) : Prop :=
  ∀ v : List (Fin h), v.toFinset = w.toFinset → matWordProd K v ≠ 0 → w.length ≤ v.length

theorem shortest {S : Finset (Fin h)} (hw : HasSubsetSpanningWord K S) :
    ∃ w : List (Fin h), w.toFinset = S ∧ matWordProd K w ≠ 0 ∧ Minimal K w := by
  classical
  let P (n : ℕ) := ∃ v : List (Fin h), v.toFinset = S ∧ matWordProd K v ≠ 0 ∧ v.length = n
  have witness : ∃ n, P n := by
    obtain ⟨v,a,b,t⟩ := hw
    have s : v.toFinset = S := by
      ext i
      rw [List.mem_toFinset]
      exact ⟨a i, b i⟩
    exact ⟨v.length,v,s,t,rfl⟩
  obtain ⟨v,hv,hn,hl⟩ := Nat.find_spec witness
  refine ⟨v,hv,hn,fun u su nu => ?_⟩
  rw [hl]
  exact Nat.find_min' witness ⟨u,su.trans hv,nu,rfl⟩

def seen (w : List (Fin h)) (i : Fin w.length) := (w.take i.val).toFinset

theorem seen_lt (hn : matWordProd K w ≠ 0) (m : Minimal K w) (i : Fin w.length) :
    (seen w i).card < w.toFinset.card := by
  by_contra! large
  have spans : seen w i = w.toFinset := by
    apply Finset.eq_of_subset_of_card_le _ large
    intro a ha
    exact List.mem_toFinset.mpr ((List.take_prefix _ _).subset (List.mem_toFinset.mp ha))
  have nonzero : matWordProd K (w.take i.val) ≠ 0 := by
    intro zero
    apply hn
    rw [← List.take_append_drop i.val w, matWordProd_append, zero, Matrix.zero_mul]
  have := m _ spans nonzero
  rw [List.length_take] at this
  omega

theorem erase (m : Minimal K w) (i j : Fin w.length)
    (lt : i < j) (eq : (seen w i).card = (seen w j).card) :
    matWordProd K (w.take i.val ++ w.drop j.val) = 0 := by
  have sub : seen w i ⊆ seen w j := by
    intro a ha
    apply List.mem_toFinset.mpr
    have p : w.take i.val <+: w.take j.val := by
      gcongr
      exact lt.le
    exact p.subset (List.mem_toFinset.mp ha)
  have same := Finset.eq_of_subset_of_card_le sub eq.ge
  have spans : (w.take i.val ++ w.drop j.val).toFinset = w.toFinset := by
    unfold seen at same
    rw [List.toFinset_append, same, ← List.toFinset_append, List.take_append_drop]
  by_contra nonzero
  have := m _ spans nonzero
  rw [List.length_append, List.length_take, List.length_drop] at this
  omega

theorem bound (hn : matWordProd K w ≠ 0) (m : Minimal K w) :
    w.length ≤ w.toFinset.card * d := by
  obtain ⟨a,b,ab⟩ : ∃ a b, matWordProd K w a b ≠ 0 := by
    by_contra! zero
    exact hn (Matrix.ext zero)
  let tag := fun i : Fin w.length => (⟨(seen w i).card, seen_lt hn m i⟩ : Fin w.toFinset.card)
  let A : Matrix (Fin w.length) (Fin w.toFinset.card × Fin d) ℂ := Matrix.of fun i p =>
    if p.1 = tag i then matWordProd K (w.take i.val) a p.2 else 0
  let B : Matrix (Fin w.toFinset.card × Fin d) (Fin w.length) ℂ := Matrix.of fun p j =>
    if p.1 = tag j then matWordProd K (w.drop j.val) p.2 b else 0
  have pair (i j : Fin w.length) : (A * B) i j =
      if tag i = tag j then matWordProd K (w.take i.val ++ w.drop j.val) a b else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, matWordProd_append, Matrix.mul_apply]
    rw [Finset.sum_eq_single (tag i)]
    · by_cases e : tag i = tag j <;> simp [A,B,e]
    · intro k _ ne
      simp [A,ne]
    · simp
  have tri : (A * B).IsLowerTriangular := by
    intro i j lt
    change i < j at lt
    rw [pair]
    split
    next e => rw [erase m i j lt (congrArg Fin.val e), Matrix.zero_apply]
    next => rfl
  have det : (A * B).det ≠ 0 := by
    apply tri.det_ne_zero_iff.mpr
    intro i
    change (A * B) i i ≠ 0
    simpa only [pair, ↓reduceIte, List.take_append_drop] using ab
  have full := Matrix.rank_of_isUnit (A * B) ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr det))
  have lim := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [full] at lim
  simpa using lim

end ShortWalk

theorem short_subset_card {h d : ℕ} (K : Experiment h d) (S : Finset (Fin h))
    (hw : HasSubsetSpanningWord K S) :
    ∃ w : List (Fin h), (∀ i ∈ w, i ∈ S) ∧ (∀ i ∈ S, i ∈ w) ∧
      matWordProd K w ≠ 0 ∧ w.length ≤ S.card*d := by
  obtain ⟨w,eq,hn,m⟩ := ShortWalk.shortest hw
  subst S
  exact ⟨w,fun _ hi => List.mem_toFinset.mpr hi,fun _ hi => List.mem_toFinset.mp hi,
    hn,ShortWalk.bound hn m⟩

theorem short_subset {h d : ℕ} (K : Experiment h d) (S : Finset (Fin h))
    (hw : HasSubsetSpanningWord K S) :
    ∃ w : List (Fin h), (∀ i ∈ w, i ∈ S) ∧ (∀ i ∈ S, i ∈ w) ∧
      matWordProd K w ≠ 0 ∧ w.length ≤ h*d := by
  obtain ⟨w,a,b,hn,l⟩ := short_subset_card K S hw
  have card : S.card ≤ h := by simpa using Finset.card_le_univ S
  exact ⟨w,a,b,hn,l.trans (Nat.mul_le_mul_right d card)⟩

theorem short_spanning {h d : ℕ} (K : Experiment h d) (hw : HasSpanningWord K) :
    ∃ w : List (Fin h), IsSpanningWord w ∧ matWordProd K w ≠ 0 ∧ w.length ≤ h*d := by
  obtain ⟨v,sp,nz⟩ := hw
  obtain ⟨w,_,b,hn,l⟩ := short_subset K Finset.univ
    ⟨v,fun _ _ => Finset.mem_univ _,fun i _ => sp i,nz⟩
  exact ⟨w,fun i => b i (Finset.mem_univ i),hn,l⟩

end QuantumSynergy
