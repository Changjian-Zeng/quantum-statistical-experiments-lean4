import Mathlib
noncomputable section
namespace LieMemory
open Module
variable {ι E : Type} [LinearOrder ι] [AddCommGroup E] [Module ℂ E]

def inversions : List ι → ℕ
  | [] => 0
  | i :: l => (l.filter fun j => decide (j < i)).length + inversions l

theorem swap_decreases (p q : List ι) {i j : ι} (lt : j < i) :
    inversions (p ++ j :: i :: q) < inversions (p ++ i :: j :: q) := by
  induction p with
  | nil =>
    simp only [List.nil_append,inversions,List.filter_cons,decide_eq_true_eq,
      lt, not_lt.mpr lt.le,ite_true,ite_false,List.length_cons]
    omega
  | cons a p ih =>
    simp only [List.cons_append,inversions]
    have h : ((p ++ j :: i :: q).filter fun x => decide (x < a)).length =
        ((p ++ i :: j :: q).filter fun x => decide (x < a)).length := by
      exact ((List.Perm.swap i j q).append_left p |>.filter _).length_eq
    rw [h]
    exact Nat.add_lt_add_left ih _

theorem adjacent_inversion {l : List ι} (h : ¬ l.Pairwise (· ≤ ·)) :
    ∃ (p q : List ι) (i j : ι), j < i ∧ l = p ++ i :: j :: q := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases htail : l.Pairwise (· ≤ ·)
    · cases l with
      | nil => simp at h
      | cons j q =>
        refine ⟨[],q,i,j,lt_of_not_ge ?_,rfl⟩
        intro hij
        apply h
        refine List.pairwise_cons.mpr ⟨?_,htail⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact hij
        exact hij.trans ((List.pairwise_cons.mp htail).1 k hk)
    · obtain ⟨p,q,a,b,lt,e⟩ := ih htail
      exact ⟨i::p,q,a,b,lt,by rw [e]; rfl⟩

def operatorWord (A : ι → End ℂ E) : List ι → End ℂ E
  | [] => 1
  | i::l => A i * operatorWord A l

omit [LinearOrder ι] in
theorem word_append (A : ι → End ℂ E) (p q : List ι) :
    operatorWord A (p ++ q) = operatorWord A p * operatorWord A q := by
  induction p with
  | nil => simp [operatorWord]
  | cons i p ih => simp only [List.cons_append,operatorWord,ih,mul_assoc]

def bracketSpan (A : ι → End ℂ E) : Prop :=
  ∀ i j, A i * A j - A j * A i ∈ Submodule.span ℂ (Set.range A)

theorem order_words (A : ι → End ℂ E) (cl : bracketSpan A)
    (v : E) (U : Submodule ℂ E)
    (hs : ∀ l : List ι, l.Pairwise (· ≤ ·) → operatorWord A l v ∈ U)
    (l : List ι) : operatorWord A l v ∈ U := by
  by_cases h : l.Pairwise (· ≤ ·)
  · exact hs l h
  obtain ⟨p,q,i,j,lt,e⟩ := adjacent_inversion h
  have shorter (k : ι) : operatorWord A (p ++ k :: q) v ∈ U :=
    order_words A cl v U hs (p ++ k :: q)
  have swapped := order_words A cl v U hs (p ++ j :: i :: q)
  have correction (B : End ℂ E) (hb : B ∈ Submodule.span ℂ (Set.range A)) :
      operatorWord A p (B (operatorWord A q v)) ∈ U := by
    induction hb using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨k,rfl⟩ := hB
      simpa only [word_append,operatorWord,mul_apply_eq_comp] using shorter k
    | zero => simp
    | add x y _ _ hx hy =>
      rw [LinearMap.add_apply,map_add]
      exact U.add_mem hx hy
    | smul r x _ hx =>
      rw [LinearMap.smul_apply,map_smul]
      exact U.smul_mem _ hx
  have d := correction _ (cl i j)
  rw [LinearMap.sub_apply,map_sub] at d
  rw [e,word_append,operatorWord,operatorWord]
  rw [word_append,operatorWord,operatorWord] at swapped
  exact (U.sub_mem_iff_left swapped).mp d
termination_by (l.length, inversions l)
decreasing_by
  · apply Prod.Lex.left
    simp [e]
  · rw [e]
    simp only [List.length_append,List.length_cons]
    exact Prod.Lex.right _ (swap_decreases p q lt)

end LieMemory
